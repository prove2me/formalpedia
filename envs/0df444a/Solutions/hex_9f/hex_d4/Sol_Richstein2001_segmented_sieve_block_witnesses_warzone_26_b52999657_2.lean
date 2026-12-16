-- Prove2me | solution 2 for Richstein2001.segmented_sieve_block_witnesses_warzone_26_b52999657
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:33:44.041918+00:00
-- url     : https://prove2.me/submissions/115ab1e3-b984-4293-af89-65e8999062b4

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999657. Every even n in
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
  0x81e0310002448012080002b08002e305fcc9005408060f500e540804608005ab0d35fc846a080e8bd00026080a80800bfb53b1f0801c05e0f8003e08633250001f4801209af5800160800fe90a602c800c029c94003e080863f00f9b8801e46e46c002e1d33a000e008007275df1a08078080120d0d8a708010080269b0294f0812c064ed8000c08007550800851001f21002008000a70be5e0809a1c1e1400aa0800da30019d8801008002f9005ec880720800a3900af2c803208009f70058d08018080115900784080a24497a4003a081c60f0001c88156080008b0a05e48186793a7000260816c4300025480880801945003aec804208000c108000c7071af10072080047f5e2a5c80020f10b8001208006a301799c80040800d810039b480060804f8101ab50801a3e2214002204bbe800540801e2f004c508014081690f0002188028085f507000048802608006230178f4804602ca60003008014b7055e00800e044dc4015c1a9d5c155a,
  0xfc60c000ea8d118003a080004726c64c8002121c3000124547bc001e0bb2d00088c1a100002c083a8530000b8801008004453f27d88024080dbeb00054080060800ffd0a27748030098f78d00000c806e5001e80004080057751b010807a08041b7031d548030084eb6300007c801c08003e53fff84801e0c3ca80050080050b019c5881ea0c600c01a608051170049a8810c01fb3001ce0c36e4016408009591235bc8010038c040132080003b080012526b5d9002608cba65000044808408005770ec75c800440e7a4009c6deb4c00180800cc700d4f4800e067208008e0800b7b0b84ac800e08025f901f4908042080037702402c80302421a400640826e81000e7c80380811cff00065c82260800175013c988008081a023000c2880281b63a80066089e249000024801a243f8800b408018430019a08070080319f094bc0800812e2100054080083f00dcd8804e080a1410003f48030,
  0x384d8c00065861a00018080074507a190805408fa7800600800c2500da88802c0355d000ea232c34004e0b194000460806641020724803203cd70002258b264000e0f9370005a08006530fab1480040801ae300095480b6518a98001c08005271230f088180801b4f015ca0801e0e3e6c0028080217d0198cc801a08003ad0159a080120800fb302c78c800a08001eb080027701a35900025f67d4008a43d1500004642168006208001fd228634806c0f60bc000408037a3000a5c803e983f1800641b31200006080c36500102c80260817419000ea880360ad26c006008005f300863c8006ab995000580830f23000060804408009c7105b08802252b8ac005a08072250077a080240a813800660672cc00ce034ed0011e679af403921e1f1000520803fe9005424819ec8ddb002542f7128002208006cd0ef3dc8060,
  0x32550000c42ec88000899b6c80018023498009023d2f80072b2dc2400a2d386b0042a080038b00b9dc81c201ccc8030208023e30d32d480480800833045f8c8006075de8000603b9cc00420806ccb00287880760800617021fe48036081c7fb0008d080147646c800065492cc0018080089f221b6c803a0803f3b0037c880c02800003848908c0200800fad192de880585feb48002a7fc89c005608a85b30000c8800c09283ad000010801626b0d4001208003010800565007fe100260f0e74003a7e17a0004a3eef6c003408193e70010bc806c0800053080055702b9a500c80800a2142c3448046084ae4b0003f081e2088f713000034861e0800dd37e7ed080a8080aa710001608034080065b011d78802674ca740016080017b0e17808018084c00700015080120a1dfc0006080014b0250e0802410f2d8001a0808e7500026c802a08029d70ad0908028080043f1a1600802a,
  0x805ba302503c8016080058f0c0f30800c080ca4b00163880020801ead0bd0dc8082080429d0007b0804406314801962224ec036618f210000e3430ac006c1e5dac002816e75c003c10dfc4002a5417a0006e08009eb00c78480c408009ad157cbc812c080c8cf0001ec81d60800dc90efd38802aabaacc0028081770d00021c801e35671800362325b4003208006cd09695880880800095017fe88002080fe4b00496c80247ff5a4001008105190009b4806ea139b00012080546b027e6c80120800445009718802208005a706b0f4809e080cf89004a9880060a3d24014a080022d0524a8825202e87c020e86041800f0088fe4b0000488294568d4001221851f4002a0b97580028080001f0797e8803208f954d0000148004081b97d0002c480ba080002908001990fb3890026d33bec000a0800bb931450880060800e8f0089348060080002f04d1fc801411e324000a,
  0x8016cf0023d08096080004f080013d0a56b50014cf5f2c0046081e51500009080ec026578006a0801c3300f75c80860803b9b013cd881785ffcb8015ed328240400049f2c00ea080032b006d9880300802e7f00dae8803e080007f1b0e5c80120800493004df8808a08050c900ac0c8036083068500023880580c0dc8008a0800737d2dc2c800c0801271001824809022260c004408005110833e48076675a9800680800043080011920a0c9001c5728e0001a2cd8d4005e0390f0000c02f778000e35acc4007e08013d92a5900830c0805a13001a0883663adaec02ca0e6048001608001610120fc801212f8e80020274e08002a08005f3004b4c80160c41b80024080bb0003e131f54003a084e400036080037700a77c8054081855f0003b4800e044f90009408003130057a8801808004fd0508688008020318006a0800acf05400c80240801e4900087c8068,
  0x8000c10434c48006364638003002524800240808be10003608018200c70000205b2340058404eec00420843093000048801808012bf172cc8802408024af00cc00800808001250716508378081737100050080220679d40030080a40f00bf94800c045d1400ba058890001208004cd0051848090080229d000d74800c083982700008480b00353a4001838879c000408011f50b7b64804248c708001208015c503879c805a0800281012780800608332210000cc803e0801bc5005a288004728010005403d668003c08621cb000210800689958c004e080033708005810073990006029bec000608009235157f080383e6020005e0852ea100006c802408360130000b4804e061200000e2bc4b400521ff440000803389000240ad438008e080013908002a10499bd00200855c400a6b7f6c00018080087154c0f0802a0802da10517a480ae0800ab5008d608018,
  0x8002a509a9dc8066080116300109080542b910800100804be900043880e60c7aec00f408019cf14732480c20989b0005a06afc40018a7522c002e08005fb01f2f0806008000bf08000c10240f104c4080079d03d59882c2080026b02b584802c9fb0fc0004080097724f5ac80060800fd308d9488006080029500c774800804d7440024bf68cc00220bb7d0002c30a838003c082b17d000160802406c928003476a2500180341f1000aa0802303000754805a08051c100983880240b91e0000a54c054002a0804f070257b8806c0802911004560800c0dbeb8002408009f50b5440803608002c52c954480f808bb9c900001482a60809053000c288036080027701022c80660800233016420804208146e9001054803c0805d6d0002bc80040800f5307b14480720801a7d003348809008002a10166c881ac0801e0100140080480800c61002750815031b97000a210c124000a096d980072,
  0x80001d0d26908048080189d00ff60806e0800a7b001d6c80600860cc0004115c14000c01f9a4008a2e8b700024590298000c9e499000180809031001f80800e1ef4fc005a282370005a1d4fc4001008008270419ac802c0230e4005211e4a0005a033d74008c08012b3006784823408003fd21a4a4816e0800d850082f081ba08052130062f480380800fa35b64d4803401f37400180496a4002408001cd02781c80120803653001758802a0800bcb0fa6a480da08011fb02d920800a0800f0d002e44800c080150b001284800208004a3015070800c08c608006ab59adc008a080e68f00117080541f10b800da3abb8c00f406b0c4006207fc1802d07809b801b6051dc401d8080c9d900051c80120216d8000c0801697000ab080669b2ca4000808739eb0000348058029874001204410000063bc454002c,
  0x140cac000c0813d5100036c805008198bf00010c8046080094db8be7080500d72f00046092f50b00000c809049ae8c00181ff59c001a03f1c0005e16b0e4001405dcac01c008001a5025b8481940802e7f0475c480f408028d500a40480b008031c3000b44806008002f903d32480280803c4f03492c802a080049d128d788050080120d0011d8815c0bbc100022026964004208019a3000e88800e08386c5000074817205edb80038080082700c14880d008e1b8003202ab2c00880843ebf000054803008016af00d464802608003fb016058809a0800a9f001a4c80540800bc36785648042080095f00d488803605f934003c0910d40060080277f0f129c8038080178d0019dc8046080043f0090d88098218458001c080224f0159f083c255defc006a080a31f000b2883380212f80066080043f00860c804005640c001808007c30056ac80380804c8d002d1c8006080040901cd308010,
  0x8001c1836d3c802a033678000812f188003615b444006a08003fd12df68802608022a3007ed480340e4ad400720804df90045c08014080195b14853882f80824e830000a88038080012506fa1880300801945007dd8808402bcf000820218f4000c0f984c001a01eb8000220a6e6b700000c80b4080d259000b9482f405ddec0002125ea800180358d800120800bcf002b9480460801ff3002dd880080800907059998800c5775a00042cb7ea4000a07d928007808c3c29000048808403e49001f408009ad1103c8801649a5ec003004509c000e08009f743a8c0807e25194400c60800067080015d02675900fc08005ad0445c082560802bf30011dc8038ac93b40088080cca3000dd482062193b8000c0800fd306d8d08028080091d9b56e0800e04385c008208002b3080059900a98100144c05e8015408655c3000030810a45a894001c10a9c40018,
  0xca1648008abbf2f400a89c195405d4082bde7000c8480129670f8000850f3080016080006702cfc480140804e350038cc803c5dc62c00220813fdb00031880120800305080052f009bad0056080040703b5e8805a0403ac000a08017b90067b0805623a7fc00460bc3e8006208001a501165480b202b890004e08034ff01d5148014c8f444007c059afc009208001e701439082e8d371e00096080302300331483728a8d70000a08023c500e5a4805a029808006008019990151f8800c080060d35be30800808002cf02de60801c0b4558000e07f96c004e0801fd30250d080a8088992f0000e0803c082f5d300005881ec0814e1b000410804008009890057f0801a0a8d54003c0800e5d0227a48004080f035000e9480183da5ec0048080120d036e34801e0a0e6000de28ec6c00380800565005a2c800a2aa56000360806265001fbc80a8080670300146480b4,
  0x8005cb00e19080740807663014188802ed100dc00320803bff01b7e88010080493d000528802c0801da5002e10802808002410cf18080605c2ec0002a0827e99000ccc8096080033516c440801208018f5133b848030b0b074000c085867b00003c801e08024f50134e8800e080b46700241c8096080008b08000ef01f0a10010080009d08000a30ce401002a08004430da184800c08034e1003bac8054ba6d2c002a05d318000c0801e4d0607808098085e500006982e34013008016f91c9c148050082704300019c812c0802e03008d7483d85ea2c400ea08109d5004598817e09c985300000c8006081333d003de0802c081a5af000268800a0800c4003c3499ec0018076134004208018d7000be8800ec8f7a4001635ef80000c080033b15d818801a080049d01e9148004080025906de6c803003eae4006208008db007898819e028bc4007008028ed00b22c81020938b800122458ec009e2fb49800d8,
  0x3022d00090093a70001008033470258f0801814eda0003c084832f0000488044181b2000e808007b501629080240802027004038803007f9c800321532e4001812388401aa0c9380001855ebb0005208003970aeaa4803608003f10045c0801e080cf0700039c805a08571000600802f0b01f650808a07c8fc007a0802af1002bd8807e07e0f4023804dd84036c165ec400264e05c80012080179f06df4c800a08004d500a140801e12285c0030080062300257480060dc8d800ae06cb7c00c05fd264008045bb6c001839b5dc002a0806295000308803001a318001e080a4d500895c80060804fff000670804008008bd088110800c0809a4f00112880ec08029830294a082880a0948500001083bab1d48c024c08015650059ec800c84b65c003a08046b10018d8803e043664002a07a848001005b428000c,
  0x84115b0000e8803a08003711d3334800208406bd0001f080060801afb01282c801e3afb38003c080011508a070800a0800de501188c8096080006d02dc3080260df114002a080701900659080220804739000dbc803208003b901035880124009dc002e058f6800660800c31004074803e0308c0002a080010d39f17c800403fa2c000c08004cf0b6454802a05fe9800a80807151002e688098081345d000218801020f838002008001a5033298808a88d8b4002808017a5002304802408c4c8700002480180efe2c0002a12e08003a52599c003c208d9400f20de3c800d63177cc002406b634000c080082300ffcc80080800d0301fc34803408000e3897b04803e028d38047a08002330187f4826a080c3b5000160803405f208001808001cf028a88808c08006490248308030080229f058a50801e08601f90002a4806a1de6800048080008b0b42d0800c0800b9300d1588044,
  0x253e00018080b44300171080660a53b400e60805f09000dd8804c080a6c1009600802a08000d30b553c80144ba774003412cc9c001e0801b7f07b120801e0807f43000204801a08000b3246e90809a05496c001e2b47000014080bacb0004a880640808b93000d5080da08016cf002ffc822e05f000053408f95e900005880b20824db700099c8126080011b0395b8802408007575e10a0802c1de5380028080089b003dc880120a989c0048bade240012db8fa0001a08023ef0017e4808e7dfaf0000e01e68c005408003a10800641005cd5006008053f501376c802401b27400d008005fb1342a480140801655020644800c442294001237670000167f87bc001e08000290800529057fa900660807edf00117c803e096110005802fbe000660803e770003e4800e080079d00b818804c46dfa00050086410500008080a0080006d362640832008007451ab70085c892c1300014,
  0x49a58003c08016250012f0806c0800d815ed83880c808010af4a44e880be080654d0022a480b608010bb002de08004080020b00f8b8802a05535c006c08000833ddebc801408008f90b5aec80b8174f0c00064c9f9800c00800d2d04dd788264a4fb80041ac13c44006c029a54001e080013301c188803c080151f29964080140793d80012767fec00040861d6300006c8032238c48003008022bd000668806408000df4709a0800c02fbc8003801f8e800882b0488000e0801a690081d4804827b8fc001e08007b5306e20800c22ba58001e03ee84003008016f9015f04805e47547000620800fb5002dec8132080dbf70004a880b4652d6002ee0559e403ea0718900198080008b08009d901a98100060255ac001003c654000c1195ec00f60800e9b004f50800608236030000cc80540800137019b0c800c0801d2300e934800e01c9180004,
  0x80b5bb003cb4804a0801c4b000f0881667785cc00de080003b0800377176e81023a080597501ac948468084a107000054802a03181800388a09f8000a080023308005ab00bf7d00260a6f480024080326302a070809008000c702339080fc041ca8001801bcb8003c0af630003608a90d900004c80340ed8640062080206500e398805a080050901267c800c0a2b840016080169f01548080060ac21ef00000c802012c3d400a8cff844000408000a3080025102d33d00209211e4002e08002d70800337007441016a102b3c022208004eb2e3f28802408079ff016360802e080051123cae480480fb0c4001a08005990052408010080071309342081d608000fb0d1974814a2d2d2003c0382720002403ff980004054750002c02c2d80022260cac0060511b9c003205d3100016088374003265c5c0008211358c0072373b78007208016450de2dc8006,
  0x5393c4003234941800420821379000ebc8040080031d02ca54800c080076101ba4480720f58f800900652c8001e92a68400182ddadc001a08024bb003758807c080975b002af0804808087f70002a0809c0800cb904b168802608000671a55ac818008001eb00fc4c83d206f518001608027a700867c801e0801ef7013b9080240a966800202190f8003c0803577003250801c0717d8009808000a308001331538f9008e71ffc40062080047f0056688258080069d00d8b8809008000df42e2b88004080f2230001b08054080023327a098800c01cfb000600804c61009e70800c080316100eb98801a0c90bc0066906898001c080ebc1000120805c080092f005758800a080010101683c800c0e2d04007e0ce1c0002c0800607019fa88028080015b0308888030086b8e5000078801208002c50093fc800e08000170a5788c08e01b12c0024086a7bd00003c802a0894c000067d48c4000c,
  0x814a290003c0803c08036af0165a880260800137015bd48006080a10b0002908046de0b94008a08011f50287108006348c54002a087e01f0000f0800c7052280006030d8c02a82a671c04e60802a01024e90802e0201cc008c03cb8c00520816780030142bd8000c652f20006c0802659060588801408003fd005ae080165502e40066021df8000c0801feb000db0801a0800503012034805408c1dcf00001c808208011630039f08032081239d000d5480060aba40001c0760c8001e039a740006080018508003b3018cc100300804ec1000720803049bd80006603581400020811389001690801008001a3336990801e08002cf080052700542500ae0808821000c18804403625000a00801003001c508048100001f1ddba081a008003fb00e7e081440816f0f0018e88366082194100056c80cc0800d870011a4800c08015d70fa744803a9db3a8001ab6bc7c00e2081ac690000f08012,
  0xb108e8002008011d702834880720802501047fbc804cd3863c00960801efd003480803c10bcd8000e2e946c001e080d46900079080040486d8003c05fbb0006e0807255003a3c802a020300008e080428504334480500d7954006a08065e300f2108038080006b03740081b40800427009ee882dc080019100966080842493a8029c020720003a081c529000834803ccabe1c00182725ec0014040654001208018d70d66d8801c080009508000c1728d010062483ca40024080245f0ebe1480b8531f6c00323bfb6000420840d5f0002fc802281fd9800600348a800a40fc950002a08007510021d481562b37b001360ff5f401dc081de8d00011c83de127490004608130270010bc804a080af75000790800a0800e2100f86480140850b0d00004c806c0a1d615000014801608062d7000f30800804e200002801ea5000500d02500028,
  0x2fe014001e08033730018f0800e2b89340228085b90900025c829a0800a57aea1f0809651809c02880800b3f0756f4802e08002dd03ed18803620841c000c08001af0d1e5c801e080013d00d188801e080543500030c80321913d80016080028d02c97c8024080683900e01c8092ca442000584c569000ba0800347006954800c050f64001e0800eed05c148800e080064939e894807c019eb400fed3ded8015c021ca000fa0800617230d0c826c08003d104d594800c080163d001de4802aaac8b800060842ec007c088c39b000024801208007b560d2008098081eae50002908076080136703312c802026c7a4004c0806295000a8c8026084147d00004080640ca36800f604172401b80805a0d0023e4802208001b102ed2880b601b47c0030208a5c0142080059f4028888224038840011408070e50008f880100800167446ad880c2130d24018c08089db0073dc803a,
  0xd025b8000208002e36e0864801e08151e5000d588012d42f6400346a6e84000602f850006e08244030001cc8040080694f00096c800e080464502fc78804808218dd0001188154a9a4c001e827f0500078080065b5c920080180e4490000a21db9c001e0822ab7000d80801a0800b2d05983480701c49f400207715ec069c8f017c005a08012b30013c0801071c820000ca187e80020080f8350023388006084321d0000648058366e1c000e597b50001008170ef000570807208003f112bcdc804819ffec00360cc810007a08004cf27c5548058084220b000054800c0927fc003008105d9000dec808c2783e401749d79d4008e308628000608015bb092fc48066044ca000780800059080007f042451006887e2600004c0ca98002acef16c001e0800bf50039a880b40801bf70076208020080b2c7001a60806027d5e0000a,
  0xf15000074d3ec8801ba8086bc01d07a528c00121bec60002e0ae3240032114da000220ff98400140fc514001c08c861100003c80fe1f958003d2080847701262c80fc08005cb550db480040801a4d1a38ec8084750d8c00a2080326b0082b08008080004f08001370bf681007608268eb0006848032081cd000340801c4f00322880300303780018080346d017a78805a0802b69002fdc808008ed3f700001480343c8b5c009c694adc000e0803413001028801018e658000608000b308000f11d5c4500aac46ee8003608006170042ac80100996b40006080118d04da30815e08052810111d481f20215500034b010a8001815b2f800060804bcb0003fc803208084110004d8800408001e721360080140801a21003f5880280814855001c38809e080008902261c80e8080ed07005c7c816208025190d489882780e5b2800e8080055700f97882540817dc10016108004,
  0x81262b00033880d204be8c008e080112721025880ec0804d1b02968085ca0801475004a5c803c080010f080011516febd00300803c7100c29c817a13d0e0004008011a52fa2a08078080065b2739f080420800db705c5d48032288d4800240800bcb00e0808022057264006808001d347711c8010080051168544c801e0800313b64f30801e09ab5400422aa890003602a414005008007cf01c0b4802a3100100036082cfd1000904803a080107300993080120275c4005c08019cf00227c804608009c7005838806c2fa7b00012578b74019201e8e802ac080c2bd0005d0807e08008db01b24c811a08000830d740084800836f8f000300801408050b70003c88006080032b03befc8018031c84002e080040f043bc0805008001b70af960800408000bf02c0e880260c58f400060cfa40003645b60c00ba080629b011d2080240803a630716f8800408005cb0181b080a40800949002e28800608019a3044044805e,
  0x80f4a3003bb8802a07b114003608007f7060948803e082e64b00088482be0801ba700106081025387fc003a084902d000498801a276e1400640805dad000f6c800608002e303462080900e9040001e080097700537c801e8037a80012080d4e7000c9c8002080b8070003a0809015e6800046d39434002c4e86ec03be08002e700ae60814408d9e8f000048807e0f75e400320800d8100494880720804eb300037c80180815a0d001a44808208005575257e083540800527027fd8800208005ad006494801ebc183800de02d8a4009a080fa13000228801e027fcc0048080cc4d00029480260da5d000240808c470009c88064080025927b8e0802c08004ff2566e8809a08005e7002e4480027f1d700058080a387000c608008044c50003c34d6180048083534d0004a88024028e80005408015c101160880ca0800eed00638480603a8dec000c0800fad0035c48062080254f007af88048,
  0x8014b701384080060d41bc00420922ff3000010819ed9765c010001f7f40074084759900008c8142590598002053ddb8004202c434007674bd88002a72dbfc004e08020ab069dc8803c080116f0de1b0820c146d68000608074e7000b3c8034081169500210c806808057610219c481ae0800b29083b3883440803d7904fc9080a008000bf1563f08002080169f00374c802a080062f78ac78801808044a100c35880040fb160001409f744f000008803a03c03c003008031c7003f6c802c0802581000e44805a9be47800be080058118b13c81400809805002edc8042042d78009a289bfc00260804e95004678803a081b973000354804a0809b9f0029f080c40396a8008c0bf2d001b00802cb7000f50815c080176305693881a80800a8b005fe880ec0800cb52f90f080041ca5f8001a5ce8d4006059050c00280810b130011f4802408000b3080062f0221dd00360801cb70008d0806c,
  0x3016c00a6a4e380005008029e90009a080342b0cc800140590b000901f1ab0004c0809283003b88801e08006fb002274803e08012cd0f90e0802a097174002208000610598c8804a0a9a8c00e8080035f10407c8330080010d811a6481d08b918c002e08080f50007f8803c0801f0f006090805c0804ab10003c88052080031d0221f4802608000c7080017b0345c900c4080047f0eece081ec0800167080024b0410290068080d259004528800a080022d026ae4804a392ed0006a256cec003008001d3029ebc804281f228000e413f2c0048ccab44002404a2540046080014b01a1a880540809883000db080380801d2305e4c0805a033af4009a0ee5a80026080276d004ce480c08ed7d403b207ee28005a080022303b22c80e00815d49000ae480460800137020bf880780801a11170e38801ead8224002608798af0001308052028ca40006080017f7bfc00801408001e70a0168800c,
  0x95616f000030806203995c00060800281285740804c0811a3b004ae8805a97f59c00300a146cd00000c8074082190b000124814a08001bb01167881ea3466bc02c68bf6b802b8914488002408003012e7c00802808001750e03d0800e08023f30013dc802e078d980020080a7d7000788802808019810162a880842debe0002c29c7380010adf478003609d8d2700000c800c08001f3d8dac480480803a4b00464480240963cc002a080321d000ac8800c1d48a0001e7ec2340098080210d02cd7c80b84a7a44019a08005cf004030802232565c000256b888001015bb9800144cd9c0003010fca0007c08001bb05b878806e02ddcc001c11457c00a40802f7d0090d48478026cf4021e0800dff056ea080641f3a880050080263b00287880341974f0001208007c900cd14806208049df0023a88010858cd8006e85e6740030,
  0x921f300048080163d022440803808002cf24ee30800408000df02d798804e030f0c016a0804955000b08858008224f5000078803e1e253c001201df38023409faf0006c08000c1818a98803c080013d08003cb038501001c0800b1b6d78388008032ba80052154c44001885dc4c003803efbc008e0803b2305cbc8807e1d5b0c001a080008b08001150db9390004029e2000240802cff00ee08802c08057c5030280802e8b05fc0042080006708f16080120ce9f400661274100012080a7b900a254801e08039b30341d080060cef3400a408001eb0800509008a95023208007c301231885ae08034a50033bc802e054420000208178070001b480d008000bf02d924800c0803ba700095480380c139c00040801b05000b6480126b27b8005a08045ef000a8c805c0801393003784800a728c58007a249bd4000a0800095763200800807f970006008001151022b08006081930f0001fc800a,
  0x800611015480801406ea68007e080060702867c802814a6cc002c0801cc900f524800403eb44003232b828006a035ed400063f667804a008009590b2e6880363bfddc0042080055d105758801e669f1c002e0800871009ba0805c022558001c080001f2e6ad0801e0803491001f2c80480c009c001a542c3000041f5c78002a0803ba50145ec80380800c07007184803a080187d21a47080545acf180026080003db1812c806619b5f000340306780044080a8290001c0824c1f682803700801ac901876881e2cc19f4006c1dab8c01380c286400b20804c7f00034880124eef7c00020801727089cb0803001d17000400829a71000090803008566690000f0802a1433340020082922b000644804209896800300a587ab000008801052a3e800325a67dc00ba0800a750ebf00806c8fe078002e49614c007e,
  0x80056507834880a20247a4001419c81c0120122d34001e080283100b360822eb5de94005a081415b001d30806a0800925189954809c085fb1f0001a480c012e9c4006608025f901c2d8801e0800e4b38814c83ce762d60005a0c10cc00c008f2eed00006480286018b4004e0802903030cc0805c0800d21007288800c027eb0003a0801d5d000d5c809008ef09500006c8012080184901ccf88014080139d100690805a01fc94006003115c02640711ec00300802615000e5c81e608000b330a298805e080194900678c804208017a529c56880503c8fa8000a080013d00de54801e36e1a800181caf2800181cf4280024c450f000180801d1b0440a0802a080486b03f21c802408029e900065480080252dc006608052b100561881a8026fb8004a082a4510002cc80880800bdd00c5f483420800745006cf0802a02f10c00201bb06c0042d3a3c8004c,
  0x3043c005208007cd00679880500801b3114f708803c080392904a7e0801c08389810000d88006080059f0083ac8018031fd400060800133080051100d2610032080025f00fa5480d81a0eb400281f24bc018e080cd5b00016082d408018b9006ac880200800949070678801e12420400100800c89025c7480360825ea70009f080545bd9b80086b41894003a049368008c0802bbd047810801c0801d63070c08813a0808e2500c94c804c037d1c000208004d5059c188034100001154aa4080ce67277c0282080060d1f9d20804e08001070f775c808e08002e7048cd880027961240052080160f006e40801218cd140008080041b005794804805cc8c001208006651ca728833608012df08c67482040819f3900115480043a8c3c004e080955d005640807207536c00060802719014910806e08000fb0e90848058079ee4005a0b30d0003cd1cb980020080735b00309880220893fe50000248006,
  0x805cd1001fdc808208000c7021900815876e4700028269a00011022a1a0005279b45c021208008cb0e129881e0080037702baa8815a080121f161f1c80500a112c005e24e0880014084ff3700026080700807dcb001d408038080db910023f0804e0801ab90298fc802e392a4800d804fb78000c8a477000384a07a000de0824fcb00017c8162031de0005e090d7f700002480ec0800503004a84800a0803dbb008ad8802405d1b0000e080129709e734805808003370272ac8134797534044a035ed8000611249c001007e1bc005c085a97100002c80ca08dc90004408013c3088148805208000ad01f5b48012080b6b30006608030bef1400008080d3fd0017f080160475a400360b6898004208064850021fc800c04b0cc0026080094f0a0a50805e08477a900023481aa080028d0508208194081d8a9000f88807c328680000c0808077003c788026,
  0x2ec18009408023ef0006f08008080468b031600803603472c0010020db4003c03eb5c00aa080195b006608819202872c01de0f949801040801fbb006a4080821f791c00fe08005170131c0809408005cf03d968805c0800a63006a6080300833aff00068080300803b9b0033e08016080325900cedc8006022908009c080032b065b50805a0804b59000534805a5a220801da0800ec30058448002083c36d0000508028256d400020080048b180a00810608006cd1f57a48080107bac002808031b104ef9c80380343f40084648f5c00a8080f2ed000a6c84bc50927c008e0800b6f0013c88012080006d08001fd02bd7d00120231000050080576d0060208004037518007408007ed002fb08072025114000c04cb4c00b471e9dc0004784674001a17a230005408026ef00a3d880a00806b410020b8802408000970fdce0801874c2b0011a0808c17002bd4811c,
  0x2b894005a980ab0004e115c240030276f5c01f80801b3b000c3485dc4efc4400060233e0004c1d3e08003c095d2df000030804e890f4c005a074340004208000f1063174801404109c008802fcdc005008001b704ed0c8004082d871000054802001e014007608001e70ab510805a08028df0ab33c80900801bef00126c80440308cc0016080181300e0288008035f48001c08083e700036080ce14c53402260843a510002888140083ff8000a1198d4005a08005810056d082e23d6c5c004896347400541be7e4001408290650000bc8034080aaab00a97482602835f4010e08072b301dfa8800c08000250800167071e3100045caa68001e08008f90086ac801a080dbaf006ba8800a082fc090001a4801410f43c004e080364f016ea080700800e4b1cea808026080295d0d310c80160801345048378803e080f0a300584c801608025bd0550208014,
  0x8172bb0003d484c27fc34801807d21d800a20800c2508d97c800a08000972d369081b203e35c004208005ab4e6238801808036b9026d5880183a1c48001015b4780018080742d004878802608016ed0037648016d925a0005a08008290048b4802008023d5073aa4808808002ef04491c8054063c84005408008db00299480540e7e4c00060f5aa8000c080071f03ed0080180817ea9000210805a0800f6700309c800606c1b000a208032b300b5d480d4bdd414045c083377900015484c20804e2b004838803408003f50115808030080428502c160800e852d54001602d5e80030080143b012a3880060cf0b400a25af8e800080a1154f000008801608722650001a480200800e4b00cbbc80162a5280003608006c502145c800208000e3070fd0801e08006530024a48022085d100108080767300048080b0a61420002e08a5ac000e086f46d0000f880040807af9000660800e,
  0x8bdb400060800223080050b017c0100c047ea80000c391528007e602bc400040801645002e5c80440dd944001c669edc002a080c49d000450801222644c00b6080006b030ec0800c07ea78001e16c5f4007809a9f4000a0dbb5800720238ec000208000590de08080c60803e2300aa44800a08016250022e0805a030ce40038315db4002808102ad00017481820806b8700f2f882ca08268404ae080008301e918809208014330f634480180800683044dd4801c5eb30c01200e783400380f38440054080a5f70059cc800a08036e9020b8080200801f9d0094c08004080ceb70002b8804e0802615000dbc8024080035f040dc480604c7574005604e958004605a29400080800c73007e8c8054089494f0000c4804807933c0012145130001c20e24800bc4714c000040800053080011b0351a9002608042290098e480760835465000300807a,
  0x8001f30a5360800c0803c89000ac880a80802f05006f7880d40802f2900dcf0803cc0fd28000c03910000420801a6b00091c8040bc48ac001408070270002a480484a21fc001008010214d8dac81e008032f905058c8248321bcc003c54af84000a081187f0025c8801808003290179b8808c08002c501190081ce3ec98400660803d9d007088819809a94800280804b3103f8b8800c08016ed0db300807a0b9bc4003004067c0034dc7214001e56938800140525200004080d9f7001ea8801e16805400981c1e0c005e4747500032055a240018083f1a500038c80b80359c4000608003590314a080ce0804945035f1480ae0800c2f0037e8809a080096b005574813262e4100312080a91b000aa4831408042cb024b2480840803571058ba480180c428eb000004808e12bd30010208108af00060c8014080903b0015dc8048080240501651c800a0800301105720804a,
  0x80703300149c803c0800ceb0579d4802e029e50003e08008bf11cbf48024099d9c010008006f116aed480f00800f250301d4808a051558015208001b104243c80180de05c000608085a3005e888040088068900004880bc08008290983e081480800139bd71d0800e08a13a700002c801c0817b7f00033c8014080048b138c648046974bc8007402572004ba08064c9011ab4806e09eed37000010802e255bdc002601ae8800d8bd92a8002a022b640064080156711bb24801408048ef01124c802208016db0d263080441e44c8005236bb140126080004908002b303e6b900680a1b9f300000880420800c310a653480708048640048484854006c0801d630efde480fe080101f011020841e0800b3f1e0324817c0804b0b00160c81a801e594001415112400be54ff1800303702a8002c08016e5016900805e0819e8b001e84802c082188f00098c806c08000b508000c70419ed000c025bec002e,
  0x509ac02881594740080080545f02ad9c80106010a4000e080035905dc68802e08098f500036c80140806f4d001f4c80120276e0003008011ef19bb8080400800305035d0080447e6a48002a080c7ff00077c80760803e5700091881a40e361002b42360f800220315540002080006508000a3122141002a11018c001e0800a93008bd08058080006702a300807203857400c20549f8002a08000d30370dc800a080894d0002d080906819900018623520007e080317f000c5480b00d7fb400a81718ec000655c6a8000622c48c006609d31000780800233018ca0803c0415d801fc080024100ef10801e08001eb086a9c80de3b1af800d20802947000e94830002b9bc015c01f3bc016e0801c4b0041408026080327b06effc80060800eed0258b880280aa14800740813c0100017080280805a3b00d0e080380804771000cd0801c0819963000318801a,
  0x1c0a90001e0808c400526e59b0004e0800dab07449c8006175518003c61f59000143781b800be4bdcec01fe0800427013f5080ae07c5cc0096080134f02ecc8809c5fc31000320bb81c004207ec9800cc01d3b00042095668500001480122d111800363aadbc034607a49001ecb9938800141b8d5000060800eb9004384802408005950064e480240790cc003008008ad03a484803408e38c006e08ec7c1000050803a0815fd70002f4800e08004ff4cfba0800c08004d5007958800408000ef080055d035401006e07cd84004c080006508000e917a06d001a08004b11272f8800c0c8d40000a05b1c4006208006fb036f38804e084abab00004c816c08001e748c48c80500814a1d0001e4802a08717ef00010082261b6cfc00140536cc003006bc6c00060880fab00002080162917ec00500801d99000c9482740a78a400cc,
  0x86e17f00019880140937c47000010800a0639b40068080cea70001b4800c080157d0031cc801808001bb17e37c80480a0094100001480160814ad30008b880e42ba160025208063c102454c81820800dcd34c2b884ea08011a10210e4804856895c0018080ba17007074802cac2d0c0024d8f8b4000a0f2b5000081d6060003c5da50800060810399000b5c80060f0d9000ba04711c003c080153d00b48c8016173a48003e08078770009648030028ff4001e04192000460802f11003b6480021075d000040814cdd000eb880cc08000f100f810805a1640dc03aa10b2d8001c07e5d00024161d7800800800cbb49aab88012080b213009b8c805a08ec10037085cf500018080005308004a307c501004e080249b017ba48014084388f0000f48024080397d00affc8034043f4400080801d9500265480a21c7f78004eb7ea640082266fb80014,
  0x801c8106238c8034080016f08002a100f3fd00320835b21000118801c0800013080005927b4010006a4aedc0030057aa400e60800f430918088010080a349008d788006080144d1330ec80320801b050fa23880460806e8900072c8008096d5e500001c80a603e07000206f3a10003c080a561002a58806c1c8140018a1d4a14000208075a1000308803c08336a90000d08006025e0400120c1a0000660804ecd014b5480540809dc30004dc804e0ab91002e20800b2dad933c83a05fd32400140801a030043fc804808003df00571c801c0803b2300048c806008003d10120cc80309be98c001208044d700e178805a08036bb01a07c80b4080092f25b1ec8054081d011000f0c800e6f9c38002a445f84005422042c006cd210dc003008002c545930480403707ac01da064c500048481b60000e0802e0d0047b480124bbf60005832ae10002a080c437000594812c271cec0006,
  0x247c2c00a4081c2e50000ac802a2c0eb802a4066d5000440d61680004085e7b100012080380800b930378b0800a08000b508000df01b8ad0060191d8400080bcb6c000a0857a51000048809c13b8400054081365b0028f8801a0da9a4004248a0a001360d08b400140c3d5f1000004819e0800f53008d5083ae0800e7523fd5c811a080025f24ec0080060811bfd00010c802a0800065080017508ba61003c0803661002a08809a08009d90182c4802c08ea57b0000448022a495f8001e080609d0008f4809c080003b2925cc804211f6a0005a0aa42b900000c806e0800a615116f0800a12f81c0012027d380026080cee300035c807608000fb04c020806e0800943069bec800a0805e27004230803c683298006838811801a2084ec590000b4824c080055704d66480360801c2d0010208594022b78000e6925ac002408000e9010b94802a085dd0300020080244bb7b8001e8f8f0c003c,
  0x4da650004e1465f4000a0803cf100870080f80809467003e5080a208000ef03131c80462d99c0005c062ab8000c0800f2500133080940967bdf000018803e5d99ac00100801d3f032c1c804a0800cf700fab880e241b194000c0801c8b0016d480b0081ea401cc04c95c02be080005908000bf02eba90086d63d2c009439999c01e888b29c017e01f098006ea480540048080020b03074c801204010800300800acf0148e880be0276b4002a08045ef035f88801208003130698ac8014021c14000a0882115000168808c0800281059650800c0800c25026f78804608356db00009c8008081436f000eec800a257718005a080a0bd000c6c8050d280d400780804021001c34801e084d7e3000208808208001af1581b4802a830910008c080001d080004f3e057900a8080af9f00aac88550080032b96c198800e080443b02575c80100d1934000c03af44000602bd28005a,
  0x800e59021b388064219a8003480812efb0000f0806c096318002001fe2800287ccd88000208008e90e09a4802a080f7eb00017080a807d420002a080823300a51c800a01a3e80054080186704b6f0802c08242e7000188801208000a702d3d4801e053368004008000e912cee88030097ff8005a080006b0ea4a48002080077300ce8080c4929e3800500bb6e8005a0800a1f0062d4833c080014b4e346c80fa08008e100262880020808f59005f14803408015b51d85b4803e08628870001f080040804729003b588006080f1370011348026081507300017080480805903003e208064cefbc800360811cff0000fc80480804ffd0007bc809e550f60006a03335401bc0816d33002d0c800e06f818000a0802eb1012b04805a080c8ed00903082780800067042d40842c34a6d800a6081cfbd0000cc8032021bc80010d413a8004425fc30006a081561f00081c800c6c9d8c007a,
  0x800565105e8080760801b2f00de0c808021666400280809b95001a7c80122a6c60001a0805435000f34802e083765b0000f0808a0800529007b5480320801c2700897883e4080006d08daf083300facd000b4ca7c18012c205a300066406c640010a80f54003e0805aa3005de8801608002f5006e4c800c080141b06bebc802403375c001e080015d08005fb0186010044080207d01f4a88054080f11b0001f0801e01e544002e08001d3020cb88006080564d0271d4801e080043f00495080300800029080005973f1710012460a64001208019a91ca3e8800e080042700a264800a08075bb0020288084080058f004cb080920800f43003bec8022080e7670041b880440800e2106ef20803a081468700012c80b60801843001c40802808009c7001dd0806c080072707e7988048080191b02683880ba01cdc402a2d41cd0013c08005650042488042194f04004e080749b0006a880320808d5b0001fc8030777004000c0b8444008a,
  0x800c3108bb5480420e5c9800cc0800241551df080500805ad3003710809a04a43c003208001b7689b28852027f3d800260bb21f9000004800605dd60003c084a1110000988024080184d0011e0801808046a900b23080f602d2a4004c08006df9638f4802608000e508002590108a100be080097107f5cc80180800b1500dfa480b0080f4df001b7480360a480f3000008801c080014b0800463014cd1006840ca20000ab1d074001e6bb3500024084c2df000078809e0802275030b1480640801ec700d314802a33f8100032a178cc00c603ba400016022a4c07380809e51005e5c80500800397012fec800a08002331937d0801a080fd6f004924801e080013d00c200802408001f7028a7880280691680008037da8000608002650102bc8006080004703994080167f47e4009c0800c410066fc81080804c7f019b0c804803e6dc00320800d03021ba88036837bb4000608027950274a0808a0740fc0066,
  0xc4534006008e33d500006483b4080831b000fec800a0801dc500def08024080025707666880f00804ecd001d28801406e440000a1e4d340036084736b0000c0800c921a08002c0800cb500c6d080100800757004830802c0f7018001e081d9c30000ec809c0800e270015f480340808851000f0c80e40802cdb06fb1c803c0800607005244803e08000ef080026b0d48c100342c80c800300809829003018803e02637400a0085b74b000174806c08017f30035f480143789d401b007298c02260805d9500909080301b51f000240f427800500803dc90058a880d20801a11078e0c831c080009d08001991401b5008ad6c75801c20ac884009e0e7298000c080021d007c008016175c2c007e080029300598880260806b0f000b24802a02b778005810001330ee2488056080f7e70010fc80227cfa58002c0769c000780800d4f004670806c049f4801ba0b9a240062cb1740003a,
  0x800925023988800208024f701c06c806008001373f50e4802a0800119012d408036080047f54d23480dc088201500002480ae66f3c001be03f9d400040515dc000e1abba00046087aec00440800a3905763480ee0801de1000db081a00269500018079340002e0800f95002cf4807e0802ba30065b880d21b96e4008a0800337037fb0800c2325a801ac133f4000a2080025f073c6c815c80df3400a21f2700003021b3e0007008416650003c081760801981000cdc800a70014000260800e5920b1a4801001ebdc00180808cab000264806c08029e30009248068080059f020aa4803002584402800960e4001208000c10b4ca8806c075a20003e8612bc00d0080032b00555c8006080b047007e78801e06f8f4007808001cf17bb8480ea63f4c8030208044ad00220c8018130b94001216fee000340807663004488806e08001a3040d548048,
  0x93ce2c004c050874003c08052c301fb0c805008104290055e48024080011b054a64804c0bf004004a0adc7a5000008833401f92000500801c1302ed00803a049be4003c0808a1900fe1c807802799c001aa5f2f0001ed1240c001e4f1288006408017e10020108056134fe40096af5d18005e08008531d0334800c6d53e4005c2853dc0132087bdd3000058804208006654e4c3c82a68b9d980024329a70001604e96c001208090950019808042080cfef000abc802608030d1000fd0806c08044a500755880b899baa8001808b9dcb00004880540801247014bb08002080c4cf00016482082013fc00fe0800493044a8080169c8c040048080161500af5c809e01cf4800280803be300ceb881b0080220904414882ba29a7340012044cc0000a0b532c003208056b100644880060800fd3002a7c80b20809133000b5882463f79bc00ba,
  0x258188000a080059300716480080800f0b58bd1c803c080136d16c63c809608000c1080013911b84100ca0407340002048cf80042121204001e943b58003622f1e4003a080335b000a0880ba08006471e204c816208032f302cbb0841a080395b00933c80a208000a7080055701bca9003008004c1006438800201d7dc003c93608c008a15e81800060f6c9400280800af1002004802cd93bdc00300807c67011bac803053792c000c080018502cccc80c0080100f003d64810e040640007008027c100ebe0801e75039c005408013eb0013d481142324dc00560803dbb000d4880ee029e2c009808017d50abe3c80ee08004450342c08050024b60011e1651ec0224082afd700007c800c2443e401c848c754000a08018a70ad8e0802a08001850800373029d550012800c2800080d6598001608008150485948008a48c04008208022e50011288222490c5c0314,
  0x8018a7002ec4801602265007a60804c9903985c803608007e100338880ac3306c0009008115cf0004208006080058f476694801a08021af0fe920807654be5c002008003c70054748082080015d08002ef023af1001808012710039008038074450007001d610000608009071a09c4800c0820267000b7c802a0800713002568800c0800a13037ce0801226e0140024d57e84004a2d61600028080149f330150800208003a94b0a84804608002bd014ac080120800bc300f09c804805700c0096589320001e080139102b884802608003710b6c78807e122eac004602331004be08ff9c015a04356001e626498400240779ac000266e6380064080094f24864080020805b01017b84803605e5d0000608208a3000df480ea0cd7b00066081171300170c800a080663b00ab9080e40806a690002b8801a08016b50020a4801e392818002e0800a6134f29c802a081db610001388050,
  0x39fb8011a181b14008808bd59500003c8356081e3a90000b8827cd9607000a00a023000c80271a0000a2f961c00480803d19000d8c801e0eaf00003008000e90578a0800e080953900385c800a0801843003c9080da08257b90000a480ac080050b00eb44802c06a18c0024080263b000db4804e080821500d178800c3fed70000a080017520f87480300801ebb00093c8078080edf50001bc801a2bf418009a02f2a401f404589c000a08008835ae328803c080013d01aaf080920204dc004601dbe004d008014e30020808016240c9c005c08013d5000d3c809608003cb2cf210804008009f506ef70800e0800061080010f04016d0070080013d08001f7022e55000673ec18003c080008308000bf0854d1007a6bb984000608000710800139374bd1006409e8980002081120d00017c806c080146b0010dc801edcecb0004c2a4488003c100001f080005381288100960869b57000114802608000c195e8f88006,
  0x676a400180801387000d2c803e08135b3000130800a0800647003abc8068080b5ed0029448004080440b011b8c802425e12c00025326b800cc08000bf026f00804230b86c0046080085195a330804a4dbe34004c11961c000c16a13c00069913200050800000005a08009712a7d9c80900ed46c00128cb5b8009a0812c8f00057c802613bec8001008169d3000288822a667834027c0801613011aec80ea0800a575399d8847e0813d33002e8c8044062d040004080949f003fb48014056c24001c0554f40038419f2c00100ab0840006080128f014640801803c9f0001a04b53c00460438f0003c0806b3900070880360801f8500285c801208019fd0027a880146c67a00010884880006808009ef00535080422c8a7400420805a11003178800a08002590342fc807e4041d800302005c800740803119070550815c,
  0x427dc0024031a9c002a03f8c00060080bcf300340080545e6858006443d85000920873ed700007c80060756e0001218c3dc000c08056ff01387c8018150704002a0800c890055a0805a1a70d4001e0800d81016a30800c0e06480046080eabb0018e4800808069430043948066830870002a852e0c001c080317300285c80506a814c000a0335d0000808001a502aee0801c080101f06a30880aa0800a75009e2484e6086506f000088803ab3bc4404ce0cf73800080801d7d01437880060203bc0012105c68000c082c3450002e0801c08001cd43fa28808c580af00012084f94001208007c900201880160232bc00c009ec34005a2526d8006605709c000604b2d000480807e9100054080020806ceb01481c801e097580004008028c1009f00803c08001c91664b88072080110b2dd44c8524082e7290001e48370,
  0x89ac0000608002930ece148030a6d67c002a080de19000780800801d35000180802f45001dc083823c33cc065608011a101ae1080ee0800cf104c64480260801d89002d38800611d964005808034c9000a5c80500cd0cc002e03a1700018437b80001208000c501b774802a08015bb001668801a0e98fc001808000d3753e5c800608010a50819688040115b78000c358800003808047290027b080040845497000288802c08007e1006050801ea28d14002454a96c001c01a4fc005602c4c8008808001391c51c8802c0804cf10093e0800c0800821002fa8805a01ce94019009522c02160836c230001f8820402094003782474700042080d2650058ec804402db0c0012080044901a4a0807210081c00185a8cd4002208010c1052c6880260963e55000014801601a3d0000608000d315f624800e080496d0028d88048094b98001e,
  0xbe1c80036080183b002a34803a04aad8006608188b900018c802408a85bd00006c80420809d9700ddd08074ac11880130080007f029b6881340800329022d608048082426f0000b0806c0815a80016d5d83c022a11adb8001e08005f301819c804808001c90800269012585001820fa8c002e084467b0001e0802a08000ef13ec9c801e08018d102e0b080120878340018081e55700014481aa08008590026e8800e081a25b0005e48136080028100ba60801a069dfc001e08000df1ab3f0803a0806d2b011bec800e0800e6b0568a0801c882a9801ce08100b500041482960803853078da0804208be7a1000014810e08000b308000fb0f460100160800bf51ff7c480200808bbb00449c820208004b1460770808c0800161018c98801e149da4006408005e700b3dc802a11ec20002c54c4e800060800239006af480b8080325900318c80260800269314900806a084c7990000cc803815d9e4004208000530800a3102d989005a08cadc0022,
  0x35b734013e080003d08005db09ebb100a4081802b000458800681d864002a082113700021880240356c0003408003df08f958806e8f1b8c00180800e1d001a24803608298c30007a0802e080016700d4ac80180803a2b002d6c801a08051cb001fa080b20807dd5007854800830d61c00ac0801849048f3c803808005950031f480540800b11083ee481d40a533400ee01ac280048080035b014f2881ee22c72c022e08076330054708138030d0000a0080155f20d840801208020770602948080190ec4001c09d43c500000c80020801733003b60801814f27000280b38e0002408027e3008ef8806609ae3c005001f534005808014332b94f480080800c77002dec800c080102b008c1480ac0800293080037701a9f5015608012b502ea7080560805117009ac48030080276b006a2482d40802543003924801e2fa360001e22881c000c08026cb00d73480600800ce301d7cc802c8c179c007c01a3f4019a,
  0x49713800940800161015ba081c408108ad0039688004205050000e0f1f84002408000432366ec800c036bb400120829f5d0001708034080062301e078800208161a500016c808202a0c000380ea77000100802cad0bbfb080cc0800a6f053f5880200801cb5024568802223d1bc00420366f0016a080016f00b54c83fa0805b67000348816a08ffec009c0800bcf0e51ec801e38b000000a1561a400e0083cbc01e00808ff90031cc806c0800be105d37c805a083b9230000a080701db80000060804633001614801408003d7006064800430d314000c08013d910be1c80060a8a2000080801ec7009a908034080127d001068801808163c70000d880123009cc06fe0800ce30127e8805208001857bad4c80869d4348005208077ad002814800808017c90054bc80460922f80096080022312a314803208033d30013e880725baf5c001061857c0018083de290002f4803c,
  0x3bfa6c00060809a4b001bf080180a1a0000b02d3920020a080051713287480720800cb33427e8810e080692f0184e480dc095ea400240801421002c4c807a080016708004270106e901aa08018eb000d948028186a7400c21efa700294b32138002e3f137400067d58600012080033508003a9011e750006157d7000c001b99000360854a730000fc80120810c4f000a2080021d983c004c0800925002d3c80aa2d7c10001e0c628c000c038444005802a9540212096a28019e0d99c400960800d4f003b20800a9105e4000ea4dd90000c080135737c6e8801c080202d16a6a08036080059900fb348012dbb550002a09d761f00000c800c08870400382e4e9c005a080544101ce80817e080658d00a55481020800805039a808414080068300f858800e08037070110cc801e0800ffd1de60080221c59b40026080016f0dccd0807c1a923801b8,
  0x80038f00985881f455e8300144080d393001eb880ee15ae8401ca14a3e8003008108d900029880183391280010081c47d0002288056080045d039e5c8022094a1bb000018800c0802f6f012a20806c03d308003208000efd7d1cc80460801d41112ed880840800655002a3080360807beb0003cc80441cf6e400ac060ad4007edb1758015e40522c0084033ed402741557fc0012080079d427008803e08003c708006f700611d00d60cfdb00042082eb0500021c80a81d802c00660806a07011670803c0800923282198803c0803c6502d3c0802c0bd7e800ea0cbcbd100000482688cb23c001a0828e61000af08018080380b017620801808000f102b0d08036080b2ff0002fc8034061cd4026c080220f03d4ec81720d1ca000180802c93039db0801808006a10ae84080268e042c003a0803dbb05d30080020804bd900df3480340806ff7000864801e081723d0001f88048164da800c6,
  0x80bf71001ab0802e080a6c9001c2c801801a1b4001e026aa8006e4a177c00280c788400067994d000363806c4005021955c007001d694002408045770005dc809e080010f0e95408006049a2c009c63f484007c073f2c001208a2c0d00006082c6080cfb300199c809c08008e10b2bdc80e2080015b0a7ec881dc0800c8327056081fe080550d0021d4810c080321d07442480d408005c91904ec801602029800240818467000570804808000ad027420801808000fb15c6f080500801421001cf0801e08011fb00509c803008076db0018a480160801bd90011b880622745dc00100ca77c002a0802fcf005eb080180800101021d2080c80802f81017090800408003973460f8805c1a3dd001ea080227f001f2c80a83b481c001a0a33d800d2081392d00340480280805e2d00027c80fe08001b7008218801e11863c002a08000b31cae58801c0800071648780803c25c2a80048,
  0xb756000120808c9f007e14802405bf9c002a0800f4302c7e0808408221a100117880480803b53032d58805408006c50156e0807008009d900e88081ca1a769401d80805f7b0015cc809e08000c708001331e0d01056e08001a5a0afc4800c0655a40008082084003404cc5c0032097e5000043148080078080cd5b004ff8801208099af000204807a080183b01bc2080049202c800380801741013c58807222340c00400899ac90000cc804408007cf002134801e08009fd18d580818008299cf000080803008006172745e080b2080316d00e04c805008029690b500480040802683000fcc8006374f8800121254cc00960563b8000c08007b507eea0804e08001e701a154809c0dc59c010458f20405f4085d0c00660800419091eb080341ff4e8006e08000bf0eef0480100800871327ffc802a0bf298005ad4f1fc0014080276d0483648022249c180042089006d00003c8002,
  0x83de4000380833cef000050811208041bf015c6c815e0805d1900065084a20800641021b4c813808001c98b20248024080312100a9a480201a02fc0016093950b000018804806b56801160806845001dcc803ab21268008a08046d5001cec807280dc60001a108ecc00704694ac00020801c55109ee8802e08002391d51ac80f0080812f00035480144eeeac000c801de400125e50f8002a080023b009664803c1170c401120830a270006a8801201d5bc000802ebbc00960336f80030459488001e49b7ac005eb1a200001432268800780219980628048e580336080011b010194803e08222a70000d08016d2c1ec0006081e05b000078800e0805ddd00ef44800608099470018b0801608000ef19f85480a20802ee70046e0801e08005f300ce34806e2e00d8001c104f10000204b7dc00641c9f8c002c08093dd0025fc8006,
  0x137394003e0800269008840803a0800e9b02b20c8042080007108000c509adb9003808004490a69288004100001d308eb080180803b89000ba080020807eeb00602c805a0800e2112ebe8802a04d1c4000a080152b1d9d0082040b91d8003c42ca8001320801ddb00ca748026090928900001080ee08043a50203dc8080d43d8c007c082471500009c81500800b030157ec803230cb780142cd7544002c08674400304d248c001c08005db2e0cd4811c4dc35402ac080326b000b44802a2b98a0006c0367d800100b4378003c01f2f0008cc5715802ca080229d003874805211b020000e0807b8b0039a4802208006f703af8080608f01c0001408e388001229da7c00281291140078089bc8100006c805a08014d5249480804e08000df17de6480960802b990007f880c21a383c003a01e9c0001a0cd12400704fa0c4001e0800ed102d2d08018,
  0x326180052080101f00315c800ca61d9c0144438a7400240773ac0044791eb4001c080009d080015d06ad4d023c080281b00b9748118080561501a934802a08011d701b0608116080582d00f89c801205ff50007011f37000329e57d40010559b24003604b84000c602673c017606b9f800b80807d63000948802008021c70c0148803c080d53500802080be59de7c00020802333003320806c028f78000408028130141c0803c08f53ad0000188026080b4350008b48034148c74002408a3a7d00003c81b20800d8b00518880820801159004c44840408037f101c924800c104f2c00220805ea5000300805a080038b1066bc802a1630c8002a080345704620c80060800f7f001b7880143184d000720b09a4001601aa6001a0080281f006860820a2582a400a20e2d48005e080279d001ca48020081b8db00166c80f4080145900c894800680d4c8004e,
  0x800fa7009e1c8018080005307167c801408006f700808c807817974400240800137080051501608540180803d97000ea4822608311b30000a881f41633d002160808c9900766480d808001910b82bc80c008026050076ac800a08062270012c080320800617ab917c805e0804601040260809c080058100d9f88066080dda10010ec80120808119000ac88032086eac001e08d8d801808351c80010080037103865880480800c2f8696b8801283708400081420c4004c03a11c0036d8f3900056030a4c000ab2f1d000744fd5a8032ac2ade400fc088ebad000094822e080036d006220802808000a70800265068971002ac77db400381ced04000a080f7e7001cf8805a08068710069e48032080c1330024a0802e0267e40060377f1c00c608071d10067088006031ee4001a08003a904779880780802b33003a48804e08053990031848006080f7f10002e08028021ff000180804f67001da0805c,
  0x2031000240863dc9000078801e08001991b44dc801e081bb81000870800e083578b000404849208004b10172d080044b0138000c1bdb90001e0801a211cf2b4800c08001f70121d4807e0803bd1028fe08020169ae0035a080a82900676c804c17b17c001a08d2200030080668900c3808010080019905d12080780805fb300c270802494e5580030080675b002718805a0804483019524801415323c00400a915a100000c80c03741cc0026080b3110090e0805808008233c1d10806e08fbe9d000014803c1cf1740048080f60b000e84845c21e46400de3386c801c291fce4001c082951900024c80062c5e90008a0473f400321156d8004c080055120e440805411656800260800011080063d0dfb4d000a08675590001688050080307101047880e80874e070000a8805a080728f00267c80063537d80024080037301b840801806a6b000721bd3740038080036d00cb14804c,
  0x8e77cc001e08002771627e0812608016690310d480142088dc007802168c01d2082177f0002588180107cb801ac0823ced000bc080245188b8002a0874f3300017c805a0800377080047f0054b1000401f368035a080614b00d62c800606b4a80020a6cd18002a08b98eb00001c80128ff2f00018039dc000d20800257080049d0067cd0022241b780018080c50900946880444e8720003c096b9c7000028805403b78000060216c4000a0800511419a60802a08004e1033a5c8092059c080064082b4950002a0806608009f500e4848062194f5003de080127d0159f48048080326f03c71c807c31b3b400ae080c4d30065d08014080d085003e1880ba2a833c023808f9ef3000024800206c3200012c9db5c001205fca800287301b8004808066e30002b880da02a364005ecf7fc8004a072eb4011480ab84007808012bf0011248046,
  0x8002cf006af08028080f6dd0001808002115aa400220644280020080077900b6a8800c080d783003620802408008ad0037888018080119b06dce8800ad01f1c008c167a44024a2c67480020080017b2df57880120800425006ed4800a01c2300014078d2800543072e0005a08012af0019f4802408dea4f00004c803408007550a4d6c8062080335f0031b88064080458f0069308006081f92100009c8030080a0b70002ac800c0365dc001e080076d002430804e04d784007a080d531004d2080760863b1100014480200807589000b14809a088d9290000c0831208000595395ec80621969a8000c080023b02024080042bc368003c0800071037bc0814608023e30007c4834c080fa9700458480385fbb4c001c084d78b00009c8060080260b0076ec80601005e400b42632ec002c08003d1037e5c80222286f000380805eb700ae80800c08013d9245e28800c1f4f9000120f8df40028,
  0xd2b4e400b00800761062474805a080c9790003b0802e1377e4006808008cb00a46c80180ac3f400280801f49030954801208001a300b040800206e8c400663842b0005408000ef50f5888064080207d00210081800a3e00015c08164e90007088044039340000c094b38005a0891bc50000dc800a05ffa0009e080f3050020748024080080f01f864809c1ba2ec0066080016f05805880e203e3f4007a0804f6300316082b6080094900801c8006062778000e0c0cd5d000004800408000950eca24802a6f72f0002a046c2c00309c516c005c061cac005a0f43f0004805b7000100080020900870080a205daec000208004070c99088030080ba61000178800a080144d05012480021beec0006c080002b114598802e080091d012bf481bcd1b23c03e60249c80028080101f033b58800c080013d041760806208004d502590480520800ab561a5c88014,
  0x2069c4009e081608700070080580800edb001b30802a0bf21400620800cb315858881661cc14c0338080637700c85480761b8cd0003242115c000a08002f90070f8800e01d2ac00281aca9c008a080bc8f003438806e3a3ccc010e08010a3011660824c14fa28010c0800e711043108006096d7d900000c801e1053a8006c086f2a5000090803008008bf007ad080080801ce11400e0803436bd480036081027900555c80aa08180130004788018082cd55000788800c131d70005492831800c408004eb004ec0802a9948cc004208146cf000828846a8baad400fa06762000480388b0000e0802329024074801808000c708001b102cce50034172cbc001e0801ab903a3e0807a14096c002a446ca80006aaad0c006402f3640036080602f0021d8837a08a16c01120805491003a808036080ce7d00548480020c05b000300800b03089ab08046,
  0x802cb700073882f60879fff0000ac8010080121d000f84803e182ef0001c11bed800840d4850002c081fdf3000388805a0433fc00060801c8b00a5c8803408005aba8b6d080440805e21000a2880400b5908006c08003370f2e5080b6080e16100633480ee08004d50e5a58805606e63c00ba087b80f000098806a08002a15978c4813805c91c01ec06f54c0018080ecd7000114805071c734000620eaf0008a1520bc001c081135100012c800e5c08580018027778001e0691340034080029502c6dc806808038e3013c3c801e33a288000608175400d608001a3277110803808004c14bdca080b808000a3080055102e17101a00818707000eb08028080267b0023a080a2d89c0c004e08001cd080049300e881017008001e705d5e080e808001f7016ad0817a03371400540e0b2c00020776300030d83df00006a3f9dc0072152aa0000605d314004c,
  0x80063d0097b0804a067a14006a022e7800020807a2d00ea4c801c0801e4f001efc80321676d8002a01ea64003408048a100255c80080800e950a9a248030080009504d104800a0cc8e8002433726000780805617002cd080180804bb3001f80801a0802c8100163c8010080015b08006ad01953d00960803023001e00802608a6aed0000ac80280800617003d748176084cb8300018886ea0800a21082ebc80287db014000c1cd73c001a080b07b00a2f8805e6bbc2c00542971a400920800515086c808078aaa110001c11026800f602cb740002085a781000028801c0800f4f0ff7b080360801e1306faec80060802429002b388038080187f000f388004080510b000540800c0802c2f01d268806808041090196d8801c0837b6b000060804218282c001408116e7002df4801608087b30003488012080029308002e30149ad005a13161000062412fc0008046c040030080680901e5b4803a080a6df0001808114,
  0x1e9b90003a080065b1956b480201128a4006c6a0c4c0028081f1d700009c805a080022303036080480302d000180801181018d2080380802063000f108126639fdc03ae08000d30120e8818602303c005e0802c690005408026080ee7b004b7c801c080103d077c7c800808ab841000074806a1db9080024086619f0000f0803c0806c7d00070880120241d4001e08013c337ec48802c0801ac9000e20800a08000ef555ccc802608005a70037008040080089f21798080180801e3d000e70804208054a900816c80060801a69013ec0802008684a1000080801608002bd080085d005cdd006e2c5ec8002e273bac007a0802f8300846881cc0800bb90d3350814a0800b3f049a94816a959678051a080411501a07c80080b758c003617546800100800e172b94e880420962a5700000c801802ddec002a3d2cf000840800f53007608804408038c900064080725db87c0022ae2aa8008c080050b0078808028,
  0x80b0e90006d880440800aab012ac081126debdc002c08010a300b114818608048cd000fb881e00800f0700eb588010c6fe88006c0800727037200800c17c9b8009c026f70001e22842c00c01f3a7c00060e6c88000e08001a502ebec80be281610001227aa4c02ac0802b4f05930480ec0800b1b18b794804008045f703e76c80080800199019ea4801e0eadf0001056a9900002024f7c00a2080089b013828801e088174b0000ec81b4080031d04110c800601a028007208009c70021b480740a14ac002e0800ab5006bd0808a0800eb100392480980809b1d0009748168036a9c003a04507800a41611a0001602487c004208000c703c4b0800e4d660c00d804363400960805189005d9882ce080011b01e2348018095a3c0020080b041001abc805a0822d090005d880a001ce1800240801d41000e1080360442440012080008b1065608098,
  0x14198800660690d40088080006b08001f305a12d0084080071344af548002080955d001030803a0805e3100036c803c032de404f208089cf0018c080fc08004a9aa8ea882d0080018501afb880540802a1d00d6808008198830003c02f88800460986ad900000c800208002592873a88006080061f09c5cc803408010bb30e5d480060802ccb053448800208023dd016864800c08625490000d480d803895c000c080092b15b0e4800c05359c00460800de70103e0808408000d308001d31076b9002601e67400100e514c00140801a2100124c80660802b6f0b0b58803a0ee4f40002080c6dd00028080a809e69000de08eee2f00006480c09caf8404740800a9300f7ac804c406d1c008c065c74001e26e0a000100abf00023002ea600144108a780024114490000408009f583d6488090081bda30004c8801408004a9008d80801c027c18001e080c5510030fc80480805c2f0123b4805a,
  0x4c377c011c08023a700970c8186655b1001da083934d00010c80160801c33014730801e0800251117e34801846272c001e6148f8001a60ca84001277dbb0000408058030002b880241bb46000960c4b0c000e06f0e8001c0800011080055124a861006c33bb6800140811bc30003e0804608009a90046a4803608046b1034218803c0802fed013f5080da0812cd90008d4801c03b30402160800059080061106b2c9002026c5b8001e0819865000ebc804095da140036082f0e10000908002080eec100016c802e0735f000260802bf30028948196023658045e08000d3151b948052080059f26f298802c01fb20000c0c8ca800a203ac1c0028080099b0a25dc801e080474d009af88050049ad8002a080e6b7005aac805e08000b3021c48802408002a501c4408060080001f080014b087f01004e0f1b24007402a2140022080015d09199880320805b2b0027448066080429102f5588048,
  0x20d4c003430c6cc00200f92440030671614003a0295b0005a08011d70047ac842e080133721efc08006130c6c004e0800e210015888010094728f000018805c0800949295f4080940802cef05f9b8801e5088fc003808004810800649005255001003663c00840800dd30084548024080135d002fac83ba03cc48000c09c3900024080001f08000c51837390044049a60011a08038ff033964800c1cd684006608008ad2c4308800618a3940034414f840074217034004652e4e0002a0800d87004074807804671c00681faa1402a4080052f2682fc8110080006d03eb2480242badec002208014e70074e8800c080048b0ad4008068080215f0038308036080d77b00289c806a0815e39001ad080860800b5704ecec807608008e141593880800820d2b000188844406e9b0005e026ea40032080013308001d30124f1004c0800223009498805408051b9000ed0805a081b5ef0007a48024,
  0x8007db011d788080091b580072378a4c00603f725c01b418f74400240843c090000b4808a0836043000060803803dbb000729073dc00c40801147293db480248a57b40050081209b000154800428b60c00380e018c003412d0bc00240800de717a75c80b608010b1004b2880dc080166f004bf0815608de2e300002481640802ce9001f4c801e08003c7006da0802a572aec0078080018501807480de08005c9072c20804e2b541c019237f8e0002e088b24000c4d376c000208670a900006880ca0a5e94003c7437fc0060080811d005a3c82c01000011bb0bdc80f0080c4a500022c8046080006d099ab081dc095b5ab00002882203772c80068083a9e500054880220840fc00384eb864002e08a258006236af9400b2080081501851080b60800bb901f00c801008083dd00167480180801d630d6fbc801a0804eb30032808022085038f0002ac8038,
  0x818d450007ec807808024430017f480020a0a187000008800401d8200006080453100177c8056080170f0088b8800a01d31c003c0807115002f94809e080526d00512080180800089080008b132011008208001011785fc807e08002e732781080ae0802c8100483c8006b7b92800b40801df90007e08042080172704e03c803804b0140030080112701a44c800c0800611c8b5a4802a08005f30240a080640f1ed806f60802d4305493c8006080004f080006702f3a1000c080067f66ccd880120805419025d64806208076f1009760800a0814da300014480566e53600030080b215001940800c3166e80058041ef8008c080609d0003a0801c080033d03b8f8805a04554c00320805fd500b6308066036a340084912784001e0800059080007175a601004201b72400482aac3c00a808011e70020e480b2ac6c980002080143b2f2ed480ea080022300f560810283f5c400e297d05803ce0800a990671d4802e18a7a0000c,
  0x28f14001408011a500314c803a20f08800181c8df8000210c6ac008a02a8c00048708d300046080056506e04c8008c92b34006429b2540020046f540042081af7b000b6881e0111bd8011a0804e1d000ac4838a0800859477a0082b2467c140010080099b0043a480780803b0301524c804408000df080028d10cdbd00520808a7900b760803c080293f0026b8801a080238300080c80902458ac001c0809ebf000b4c803c01cf74000846af8c000c05e78400242f33ec00540800b47664a448046080043f08004690105c1001208a01f300003c804e080011b0800425013c81006e08013270014bc811205f58000421b0e4c000c08006d920d99c800c0800d3d42f21c813e0800c5b01f590830e0801567004a3c800618a708050a02e7540046080201d05ccb88104080057702d880805219c56c003008241ed0002c480420800257b89428800632a99c00143a64fc0034,
  0xa96298021408001c100fea0815001f2c000b6080047f1b228480ee08491b700034881a60b90dc70000048160080754d0007ec816808004e1223f2c804208017631017d8804a9735ac0018085c9c002a283700002201f164003801f0f4003a0802c57002898801a0800067a6623480240a558c005801a6f4000239eba800400dae38003808481bd0000c8803a1a0f4c001a0808ce3002770803c08029050149a8809c080030500b860828008476a50001e080c808022a306fe50806404c428022a0800443100154802817162403600919d4009032bb3c008c0800b8d0125bc800a08002e7031488803014cc88001e6b394c0002043d08002808000ef010098800c0d8870002c08031f7001bc880100c112800d21aadbc0044080335f000b44807614d840004404d67800965d841c0018074da4000a0582a80012,
  0x46984002e08085db004da08032421a84002437ff6400c0081546d000904802a0800c770dd1e0809603877401200caac2f00000480527a71b000e0061f7000d20844c5300010c802a08012713da6f880220800a57009d5c802c40e4cc004003eacc004493ed4c001c080062b11ea1c804813bce4005001e58c0082080425500043880f2081a9ed00010c834e085fa8f0000f8816c08001b10a82d0804209f60c001e92feb0003c0800c910a3a58806e08c69c700002c803c043f3c002a0802527012110800408011a70ce268801201ab8c00062d0b280078080015d14035880ea080271700561c812e080beb1007588801e6ede5c01a20a4b98000c18df20002c3e7928001608003f100bf7c8080080be6f00055c801e0800ffb01f5a080360804f6d007b7c800c09d74400f40803ba70015b4802c0800209028214806a0abfa800c00801d3902d7f88020,
  0x2db3c001e2d8950004035eef0000c0524b8004e08297170001ec800c0801273012e1c811c08026050023d4809a08043330217988174081c27700069081b08cae70007e08021e900669c841a080195b05d42080560801e8900406c803c08039bb0016b48054080472f0150bc8010aa8e24003c546b34001e08000b302d600809e07951c001008000ef03b55c8038080de4f00554c80421f2110000c0801607104698801cd771200002160744002a03d6d8001019a3e8000e080002506a664800a08066cd00097880442360f0005a0fd2f400e814a2640032082b3d90000b8806c08008f999a490807008001cf0815d081bc04426801bc347ca0003e0ea964003c0801543005044803608000132195c0808e080c7c1001af4809e08022850006f880ca08001df08003b3007ced01385b84a402760848dbb0001c88098069b98004c100002f9c7c5080b41233d80026,
  0x802309004cc0805e08027e305d5f480020ae980004e080e08f0003f480060800ac12d663880180352e800be05025c003c08774b30000cc806209d990000a0479dc00620495680016080015d080028105f0dd000c09de8400a20c9ff0000e02b9c401120558f001160802ec101c534829808000b3016dc48014073bdc000402b89c002a080005908003df0b33d100620801d390d891c808e080279b00ef1080b40800dc903ce88813408059e300134081440810693000128802a0803707024eec80d00800e87003c0c802a08004cd02c37080500801933113b10806424412800140806e89003220809c06f29800840303a0003c08038a7000c98802a651704000a0e5bc00038028ff0002862e080001808ff6f700003080420800bc3069f3c801808018671e2c34800609f51000180800269026e208012080001f08001df2d849d4002081fe4f0007b8805a08d9c400100801ab1022254802c,
  0x8000bf08002231a1b410074080b7d30003e88022070bcc0012080017502b8f0803e0c4db400040806e810034a4800208001f301e5788052af9d7c029a1082d0002a08000e5013c2c802c0b45bc001808002330800239006f1d037c29a14400fc0843d810001d481320c38a0005c08059030005c8801678e9c4001a73d3f8004208006a302d29c800a01c95000ec01fa68001801b2c800060811b210004248018882574024c08054e90041d4805a0800eb7214d60801c0801ddb08437880540801159001440801a09356c00c0138fa4005809c66c003256abf800845eddb000341b9048003c08797bd00003081980800cb31661a081921717d400bc26272c0012080078b01072080465821a400bccca3640034080097700972c81106f2f240160036e0401b807d8dc01b41cdf04003e08000b51ae9008006080006d02d1b4805a,
  0x93aa54006aab3120003208029a705157480105e77fc001e080ebb70001e0806c08150f1000888801a0800e270099c4802e02cda80198048c480284081b57d0013c08024080036d8e0d6880ba01ef34007e08053e900318881cc080003527c270801808649e50000c080500c70a0000a0801e1301f6d4801a0669b80066080d03d004a14803009d625700001480640803ab700074480780804b65007a94800e04be6800040826a85000210804a1cb4cc000c195e0c002e03e328001808029030a2948800e08136250031f4801e08009710eec4080a0080f21d000180808c0805617015898837c7c4bb001f4080038b07c80880a204b01c00340811bfd0008648024106fbc003c08001b1011f1c8068885c2c0040080430f0182dc8056b66ae00150080028d54ad808072a17b6c00066350b00076365424001ec3a90800ae080003d08b824801e0803eb9006e108048,
  0x357e400240d611c003008538c001404d26c011a0801093191f98804012dc08000e48e68c003a08011fb001338800208e56d90000348034080173300621c801a1025980012bef87400600da32400120801f9703d510803408006cd0059e8800e081fe130001348072207ec800d2081ebf50000bc809c0800397005324808808de4c000e0d8ac0000a19bda4003253cbe80022bde3dc001e080099b0070c8802a1e237c005a08022630036c081e8080064100b41083d025b6f002a8ac8e80008808001a30800371018811004423504800588754d8000e080671f000e14804e0820315000080800c9655a8001806cb9800340801c4f0f9510804808021b302f040802408000f108001390301f9003c0e898000de081b2950001a4800c0801c2700114c809e08006110095b08070080092504bd50800c36ddb8007208024d90c84b4801e111fa80032,
  0x31db0000c080d1690001b880580801fe101324880920800cf70017a48010080001f080006b8037fd0012391380003e08002a50067fc802a0803ffd00e9908078079c400034080034713ff6880625cc5cc0006080ad5d000218806024648800cc0800095019f7080ccd609a8035208022090008c481920800c91006870810a83c2dc03540800b9302e484803008004b10c637c800a0745e0003605fc6400180821adb0001ec80140810123000d6c80520800f9502c8f880481c1508005a0822a8700006c8030038c34000e08005f34ef3f8806add4ec400080a040c004c14100c004e51cae000021f3b34007e080011508005990294a100300d01000036075434005a1869e00024762808035279260c023a0800065080006b223981038a08435470004d480860801a89000ee0801008008c30162c0802634ef1c0030080227f011d8c8018080064700254c80460800eb70096488036,
  0x8000d303174084c42c26a8001c08005fb438480802a0803afd01451480360833dbb0000c08068118a30000a0801777036aa4803e11daa000760823135000abc832002843c00480b1904002a07619000462a34d4002a080027700c6308036d3c884006e0aadb0700000880040803d6f062ee08012a408bc0018112c8c00800af114001c08006070516e48008080014b080024100eb6d007e1cc8880064080002908004492031c10014020df800ae5e2bcc0046082ca1d00021080ba080010f02597483ba08016eb03988880420804fcf000d44827c080017500b78480620abe911000008809c1819d000280e0400004408015bb081008803a080134f01352480a4080062f4641bc804608001b108003ad0131d1001420e268002e21924c000e0443f00072084d92f0003948024080080f02bfc4804608004a9007c98806e0f27f40064080050908aa8c8044c24884006407596c001a,
  0x138e48001e0803f910022fc8042083336b0006c8804608028f7000e1c8036080052f27990083d40df0d8000c08003b301aa4080180877ad900017080223518f4000e0800617077170802a080295d001e7c801262c5e8003c0800f67008e40806c08000831acc788034a15380003205d704003408021e50024b4801808355ff000324802c080078b00ca0480580236f4002607ddd00456081acad0000a480160800557046b18801e080026b08003b9011bd50054452fdc008c080028100613c80122e6bf8000a0800209110874800c11b43400f024b67c026c0801fa506f9d4814401c0cc0022080223105dd38803808001c9540148800408312b9000090801e2bf8b400260808baf006a1880ac04a310005608549c10000ec808208004bd174d808002082384001208018c7149a288036080146b0028cc80e207ff38000c080016f07413080300812a63003ab0803c08015f701e4c8805c080007f0cd28080a0,
  0x346ae0001608005c960fb648038038c0c0054ddcce40088030e94006608005990cdf80801e080064704017c801a0b7f50001e080220f004084800406d7940014116d1c002808006f71aff4c804408001b7034b5c80a20a0880d000008872608053f5003e5c818c0800f17366214805e04f638006276cfb400340dd1fc004e0376e0001212819c002410a5d40024100047f00f03c803c080539f000c6c804408002c526434c802e0800283153ed080180431a0000264eb8c003608010690012d08028232320003c5d7f38002c085a90002a02c7f40018080094d005b1c80e202d61800a808006f10076688018080ddab0058f880304192680054080041942750080860800665270544804622f488000604cb2401dac6ef880234080013301344081ce76632c004e03af08001e08017e9006d1480f00813d57000a44801a,
  0x804c6700d204804e46a0000016082cf2f0000548002080169f009bb080540800be9001e5885ac1105d0004e08002f51fca2c80703f7e9c004e080d9810001f8803e200bfc000401d01c001208128390011108048100007f05868080601f11c0000e0802077018f8c803a08007cd220770807e1baf14006608026b30006188036080a8550003e4806008007f704a93480360827ae10003f08038080002b091be08012034dfc012408094b5000564800c0888d5f0000fc801408018df0010fc8012080bb9d0027b0801833e8600022d48fbc000e4fa800002e2b400404da0800049080022303efd102a6034734005415a74c000858316c005408e763d000034802e405ee8006609456c00740c842c008408002e302e43c8040100004906bfc4801208004270666a880500a73d4f000008800a080036d0136d480da0800607003020802aa4297c00820329e800020801085002e6c8012,
  0x8001371d1680803c089184f00005880120bde44004c080454100339c805608004812e5820801008016e5264a808036809d0c008c1d0b6c000a080022d011e088006083c98900003c808a08000ef080011b01e6490050089da830000b8809a08005ad19dba480140800cf1001a44800a29a258001e0803c1700cf0c80140801d3f0011b48082080144d27c87080483c1ec000d2080351d06c54c842208022e500b84880c4048bd0006e03373c002a0805a29000820800c08027a707119880120800167328d54809a080b98d00021080126a331402f604d260002808017330cdd70805c083c19700006880f01b1bb800467a3de4002408001a5016c8c801808000e908453480262b6fd8000408000bf07afa080d8080963500c210809619e81c008008014b10043b480d2080298702e520812c05850801aa3ab494001c0800ce30ab9fc800ca0284c00180800abd002d6c801801c644001abbe17001da,
  0x801fff085e9c803e035ae800b2080217d002c9480060806ac9000228808008115cf00114881720870de30000248006080130d004d88802401d2200012080d5ef000d8c8050081b5bd0007f4800c2ab5240096107fd8001c332d6000120b1f6c001403a1ec001e094df2b00002880220806dcd003b348056035318005e01a2140218080161300391c82ec080715f000a5c840208015cd03fba080120836077000354800c05d984002602a428000a080c9530023ac801e0802e2d0052c880380800d03025168803c047c60002a042a7c002806ed8400028b0468000c1453a000b4085aa33000278809c0803ec30143c0801e0811ca7002a9480640f812400504ad1340004080055754eea48014080258101e5fc801e097e1f30000108040077eb0001808005b35cf280802008041330581c0810e84d1e400be08410ef0002e8855a08003c71a54ec807e0808acd0011a881bc,
  0xb53a90006008002c502dcd0803a2e30d400c2080cb63000658800a0800c5f008ea48008bfdefc001c248cdc00140a414c000a155a0000de1c98b40098336afc00dc080084100dbb48380080065500b86c8046110b50003e0b433400c6080068505621881a4236780021c441788008e114edc0012563418001808003d14bee088008080258d002e1880582706180006080a55b00216c806e080051b0c2410803a08031ff066bc48008571e1c000a08008590082c8802c080033d022dc0806435faa8004208169e10006cc809608000e33160c88020080038f016e588102081407700033483b40829eb100020c83e40335bc00060801b7f0022d8801602ceec000c0824ee90000e48024080061f0045248008203b94002e080094d9438f080180224a0007208000fb02492480260800c7760f8b08004080570b0130688018030d380006c22f140054,
  0xccdca4004a0882bcb000038803c317c0001961364ac0018080370300063c80680809409000b74803c080064710937c804e22984000b205f6c4001802ccac01ca08207fd000848804e15fe84007e5a200000d603993c0006a53af8003242a0c400461002e6f00136880a4080042700bd708070080005308003b30a05f1003672cc54002c23572c0028082431900033c801e0808d0b00afe0805001c7c000424c295c005e08014bd04c800800e080e695002ca480ee086b78b0001688140083f45b000118815408005d50acda0803ea5c734007e065f0800040800503008b20801a1e592c003c0801b6514dacc80420e045000040802f7d01576880500802add003478816021cca80176080112703ba5c82bc080138b00b634811416ee64003e080011b1fda40802e0800d8b00114c80ba08007c3012690802608027550c3e148010080017b260f4c80142d53240006,
  0x8128a100185c801609f8f3700001881ac092a423000010814a03cb3c003008002090a3714803a08029690929b8800e0591f40082080151101d778806273e66400040800d2d00bd54801804290c0068066adc002e3f3de0005008b7a7b000040803408004b1d1bcf8820a0808e010015e4801e083ca9900004881746341a0006809667000061ef01c00240800b89002c7480160b66d0007812bb2000b40801f9112a7b8801a0aa7f40024080325d01772c80300a2e240016080015d01e8d080ce0806c3500035c80c008d494004e080009501a06880ea1bb9cc011e323fe8006e08000a302a0bc80460800833005dc081ec0258a80008080da9f007148807c08006a1062820803217136400f42c285400de8e6cc800e008007cf08409882860808a6d002ae480a2082f98000c0a5ed0003c042d0800680298a800180b39c80016,
  0x8001670a3e6c800c03e5d40048080025f00d1dc807408083dd009c2c8246108940033008035bf021ce080400802eb1013c2080740b17b800101f810800320c6604004c027a74005408003e500d35c824c08000f1080017f0f9a8d001e3c6a200024080072722fe7880680ac618011e458514001a3337e8005408023330e5eb0805a032cd4002e8618a000080803b1b041ed0807601a1e4019e3dd02800500808cf3009de8804609675c000e080a1c3007ca0802a0262b40072080008b3896a88136af57d402a6092f7000065b0f74002008623a7000064801e3e7c68003a0803db5005c04802008014bd0019dc802a062ea000420814c230001e480a208000972af7d8812c08000a307d780807603a26c000e9dd40801a4080017f04e77080100721b0001808021350086a080840203880018080006d02b3f8803605928c0014,
  0x1864d40048d18ddc00020823cd70000b880a60c6bac000e080007f33265080dc0f96a800c84609a800940ac260004a099ddc014408006477a755482462b5ae8000c0c32600148100009d11eef080186998a0008a0800acfa0b86480269dcc4000040c949800cc0861d27000060807817ebf0003c09b48a3000018801a08cc11300001c805408006f70a1444803414f1cc00023454d0001e17b43c001008649c00fc0802ba3000bf482420800b4702c428826e080159100bc3481b2080468d00339880cc18cdc000c008003fd00a3c081ae080028308005ad005b2d000e1866880004081ff390000c0807e08016a9009aa4800e0c773800166ab594002008005a700331480520f2598002c2eb5c0000c08018d100e3a8807c080005307f830801806ac8000360802a01000b948044d8bb0c003a080018d08002d702623900d2066234000c,
  0x8016a90a2c28807e04ceec0052229278001e083ca7900012c853001a0e4000a0800a3d0026b880140808b93005a1080a20568240012073dc8002a080213500afb4801e023488002816fd28001408010af037a0080040803ab7038118807e081952b000834806c16296c002c0813cc90012bc80460800dab012e40801a0800f0d04daec80ac080619101a5a480020800cc7008450804e08173e30006a4805a08018eb002620801608037f30007ec80320c559000420420ac03542d850c0232080009d0ec9408020080011b534400804608011150011dc80322b92500060080065500e830801c08001850eeed8803e081507900116c801883bbdc0012db06f8001031834800240801e07010560800e0844cf9000034806401e5f4001e08001330363c0801a0801c8d00182c80a026595c007e0800e5702e7708032080030101384481c00fb484007e926e500018089b7310000c0805a,
  0x80018508001e701454d0018a15684005e3f0f90001208001fd080033b0459fd006621dd400002080688700ba34802208014a1003e2880fe43004c037802cca4005208005c900f3d880380b52f01000008801808000470fcce8801c08002410800251019d71002603dccc00040800281018ffc8030081e3ef000384800c08a20830000e480560808e750003288006080187f000b5c806a08040910146b8808a3301d400020800cb30fe1a08120392c20004c056b3800420871a4001e08001c1047ce88018111f18000e0848865000214804202fab800f408001f7100a708186080bc33009a8c81a40824b9f00024c8204064fa4036c79b33c000e0800b3f014a808030026da00030081c27f0017c080285b5f9000184e15c00014b6a2080018149348002e614244000809b234000c080049d0089548004344dcc002a080036d16438880c808e834300002880180804be90045588030,
  0x8395c300008481e608005810031f8809c395b800062089ffb900005c8028080394d00081c8066aabaa000685431f00006080eedf000124801008099d700201c809e0801f39097508809c091a401000010801c0801fff0119e880b608005650090bc805804ac6404020801d23091548805408c8c47000090805a080dc39000b6480441d16a40018080026b009d3c805a08012c1000d30804e086c01f00002c8006080006b080015120d00900160a54740044080401b000b748006127478001e519824001008032d1014334804408026050013e4809a080fe4b000750800202a28400120801367115e38800c099a0f300001080ba0805a9500152c81da514aa8004e74fe24001c135e3400c20890b000400804e370072f08042020a0c0042082cc35000168819a03cab4029803cf9c018ea3cfb80100083e4c5000048801e09f84a500000c800e0809ac3000b50800a0801e4f0010bc80060802a65074070801a,
  0x7254c0001408015f7026bd881a8045cd8010a04ce8c01620806f1100031080d808000c5b8b640822e370f6c00520805ca70021c0800c10d2f80002080b413001eec800408021d70124ec803e4d10200076104d54004202b3b0000655af64006c0802a4f01547480600800de500839480ce2927f000fc08099530084988046080138100773482002c818c02920ede88006e080cef50005e480e456b10c00160804a41001ae88012080055d0c1854806c0d43c401da080026540d56880080a21e800540f931000422bdaa4007006ac2c004408096c10027ec8022080006b1193a080a81d82f000060278c4000e0235d8002a02e084004c0bdd44003e04dc00016e080004f0319dc831208000a3080015103410100040801ebb00076880488c089800960804ecd00666c80980453a401d4a40f24001808000894502848058,
  0x8495af0001988450024ee800de0800059066d8c803ecc33d0004e27a22c006cdad12400180804a2300b2c4801608058a3019ec080a408132e9000128800602f894001208026ef0073d8802408004ff0cf2808096086ac8d0000348010084f59100027c8014080518f00059c80b8080b875000e94812608923ed000090818c0800301006a0881222e5bcc004018204c002a0800cc748d020801408009fd001b388030d4df88002e08002dd18c9cc80ec080012508001393288c500a6080a757000ac8803e3d8eec02fe08001a306d6e0800202d62c00460c25b0000e0809881000314802808002693d5a5c800e0947749000038802a5e315c008208073030002d0819808003fd0b820082c61bded400540804e9b001124803a192a08006e080247d01c2dc801608010e7023f108096618e34003e08d48c1000058800437002001040802e8505c9388024ccf8b000545209280022309b940012,
  0x7560b000e23c0a7400d80a887c0008083027100050c807c112adc00023b413000c4080899b00a398801e0803631022254800e080109d01ae10801008000e3189cf080620d793c005412421c001e0407a8007808049690043788124080010f080013d20a15101a008002230800259062c51062a08066d10015d480101032e4005a080019108003b900bf89002c0836ccd000670800c08001af1fed48801c0806c670004e08048082d27d0000f0803c316c08004408000d30bf7d080480806037000dc080f008ac59d0000a0805458623800180382d8005e0800b290027e48024082067100027c80a229a540003208012410035d48016080060700c630800c038cb8003208024af016894802e05b068004e046e0c0036080183700d7d0803c08026050059b880a20800d8d0012b4816808004c121faa481700802a650547fc8010029ba40048085090f00030c8032805250007215be340076080016f325800800c,
  0x6d3bbc002a080032b007418802a08002e30231ac80585e68fc002a18324000c00800cf100204080420800d8514373c857205c5e8010c0801feb0144c080200800355194e00809c082b2f70001b8804085ef4800729b658c003808053e901e46c8004080f563000c0c81be0fb210006c35fe88001e08189b3000bec80060800a7f01cab0800a08024fb0120e480561cdf5000b2080121d02f64c801408be47100002c800604a548002e26d36c00088ec0fc003a049ea8000c080015d100b00806c902fb801161c696c00544dff0c005a080028100616081ec0803635003c38808a0800bb700811480ac080f7b1000444812208022250007e8801c37fda0005a0818c6b001dac800c080088300d2fc825208419bd00027082d2d01344005802afb400325b14e800100e7dc800063a5c3c00360803445074b20801a2dfe24003a4c4b380014,
  0x80074b0102208028083f2930000f080540491b802ae025f1c01ba1c8af80084081b415001830800e054dfc01ea080059535aba080c203f80c004808084af01519c801c290424001a080429100736080045176f8002008001b700e06880100800151044ef8804e080725500a65c8002027a8800720800d2b0103b480280399fc0128056f2c000a080101f06f900801e080085f2191d4807a0800fb300305086f60801549000b3c804e08016d90a0a6880300810a8f00534880b80836aaf000198800808010c1001e58806408000e90229e080380804ac3002ed0804608b8a1d00005480060805e2b01a17880240801d750020d080181033e0001e0319ec0092b8b140003a084682300018c8042080027708003370099a9004234ae2c005a0800d2d0103b0806c5ec63800424bbafc002405cc4c000208086c3007e088034080006b080018d0e0b8100241224d8000245c274001c080346d06a98c8008,
  0x8003b9017aa8844a082792b0006cc804e077ce8000c08002a501dd3080aa0847e430002bc800c08029f3002e34801eaa71d8004208468cd0000ac80168ab5380030080004f08002a107c339000e080e24300146c80ac01e93c008c02494400f4092a15900000c81be0822a6b00009880360802c230717ac80181c59ac001e083df7f000070801052dd9000487be1c0008cac1cc800286d5d0800120ddd3c0024d6ba7400e07f6d6c00060805d6701922080240800a3902f198808408002b315b270817e0d0824009e08387bf000428803c0330a00052bb81ec01be02bc0000e40803dbb0005988130dbbe6800bc080062f00faa0801c2d20b80006dbbdb4001e0801e710278a080c69561e400b00d49bc00241ec424005e380d90003e08010f32a1ffc807809cd9c006c0802eb700089c8016080028301e78080300811b21002d608020,
  0x8050b70010e0820008152e10013a080480802ae30008b080400479d0005603a834005408003a9080045d0074bd004008000e301fa1c806c228b3400a203b8e00014080f499001778802e0800e4b009504802a0800133af723880121140e4004808000a70a3df4800808018a70084a4801e08162ef000f68818608061cd023f2c835e080b2130003c080fc0837e410001388002085d59500004c8006080037101d3a88144420970027a0d4154001408d3c5500005c808801fd7c00441e5ddc001608018c100345080aa08f5ecd00001c80280504cc009009f654000208030c7003cc8801c080049d005790800e0801ee30014a4800a411a20001e04d064006608002bd026718806e0800ce30024ec804e1214e000d8021190014a06cfec017408007731f7f84806608164710001488024bcb46000400340e0000cae2e980006bf4b7c00c003863400060b6a9001bc,
  0x8004d5006d208012204e04001a6c9f98009c097930003c2e581800120803e1d002ac48082151d70008a084588700003c802c08006d900307c80e2080a28b001e00803c080121d018ee8802a069d8c002a080b8b70004e08014080084165f768802408028d90009b0809a56fea4010e080422f041760865c0db638010c4ebf1000080800f070124408018253fd0002a0804fa900f2fc80180800373008dec8022095328001a80dfbc0040080094d0058a48008081fac50008848052086765500006080b65f462c005e0800139080020b09955900204901d8000408249f1000bd080267dba74000a0800ddb02cd9080067e6dd40006080012508003c704b4c9000e080504500115c80540804c57000a1c8064b7a3d4007a08888ef000068801803b46800a207c6b400780ee444035209ef7000a26aab740032046228000c0804c33000d3080640a44180204,
  0x92132400780a8ec400a8c1d55c00440456640234087e8c029a080d37b0005f083ba080098501c1fc804c95d3b4004870dcc4003e0b72380076085326f00009c80320802ba502a0e880761dc5a40008627a6c00100345b4000e080015108004e10155b1000408004a326df78801a56403400660801733001658800a08006856b3064803c08045bb0190148078080010d08004eb034ced0018080cdd900072c80740804c07002a1c806c08002870fa664800610303000044dc3b80098072448000a21e54400c65487a8004208015bb00291c801e0801bf7001308807e089b5c03d203c9a801ee080269f0081ac835e080163d022e00802c080bce100038880040802f83011be08026024c34005a08001c10267a08036dc088c0036080016703bbb88090080188f12cea8800c0813ba90001d080780279a0004c081f675000078800c211d70003c053088000c,
  0x80c59f000640804e2397ec00fc0803c5302bb74805208000ad0187f8801a082948900007c808e08030790030488054080027700d8f0855401c38800180804f3f005d6880280800d87061638800610b564009608000a3029eb0802c08003c7217558806c0800ffb055f0080a20668a4000a07c6080048594ac8001e0801edd00e1fc80740804b6d016c2480161129c8004256dabc0110080008b113834806c080055d01972c80360801e951053e080420808341003dac80ae028c00006624eda4004c08756400fe0800abd0539e082e801bb9002163326e401500579740006080033700d6e8801c08a7c230000c08002080009708004bd0189c5001003af5c000c050b5c006e0819ee90001a88010080b683004728800208010fd14198c80280801d3f02c1b4808a08032cb000ea0800608016750ccb1c803605d8e800721923e4003c080006b086064808a0800727064668805a084db5b00003c8018,
  0x800985039278800c03bc20000608f0b890000148012080076109d250809a0800827005cdc8056080129700d990801008058a900cb1080060205bc008620e8c8000608098cf00777480542c8e1c0024080070904fb14800c0917f9500002c8046080152501165880ba18eea400ea0806ceb0032d080980fd6c001002286c0000808050a1026f50804c08037f300bd48801a5b967c000a2481f0006e61af44017ebd6318005a03d62c0014083d7710000f48100080006d021384802c0804955000634824c08008330e7c3480cc0445b400ba080099b00b720814a7bd7d40102640b38006402de4000420806f650100448012080024b80458880240800823005c1080901d03100008a32be0005808000e9080013903a7d1001e1fb4ec002408165130001ec8026080132d29606080ac0800e17006df8803009483eb00001880660800e59025b9c801408003350736e481360801c7300ff488164,
  0x8045c704a85080080805e8b0055a0803008045e3000d40801e18a51c004208001bb01f600803c373e38004c080139d335e50802a0802e570004d4811608001f70176b08018080092f0028c0803007306000280856bbd000030819a08005fb003e74804c0c705c022a080051bc6ec90803a0800c410891fc808652829001aa0800e21003c8c8336080020b00a1b0802a0bcaddb000004802e01ab80000808002770271108048682ea00028063c90003009d5900036080026b00b5748084023afc00180803ab7018444800e0e291000a68b8dec0066aa6dd8000809f4c63000008801607092c0014080dea7001cac801c080056502c45480540419f4003808043c701b764810046518c02840723d4001608001cd027e7080120801a93005b8c801408182a5000484806a08125c90003f080361238640074080486d00a1d481fca4712c00a217274003f0080d55f0002a08014,
  0x3c3774001e083825d000108803c080602f003600801e0d5924007208043330007e080420800397071964812e080001f0800239074e01028008011d1013b0080020800b93003284803a080004703874880362ec014000e03dc00001608038d700774c807808011ef00102c80540301bc02720806689001b58805208003a116725c800c0801d690014c4819e080f0d9005e2080b6083d0070000dc803003ab2c0088094dadb000024800e080038f009d18804c0bb110000e03512c00660872d7f0000288064080463d0005a080180800db7010530800605c90400080201bc00424d1ad001181312e002ca080008302012480500359b4000c0806085019eec804e0801d99002458800401a970006e080028102195c80580800959010a04804eaab7b8000e02bbd4003a080006d0344b8839c0800c0b0fbac082528c5c740006b419b0000e08047830003a48006064558001008002a5010ba8800c,
  0x800971bd68f480080802b1307115c820419bfc400c4047c4c00f8080028d03710c800c395edc006452e1d4018008075f5012ec483d404ee3c002208033cb03c8b88006080044f0c5b448002dd06a8007202e30c009601b808002405e7e000405a9a20004a5be43400460803091001440800c0800833005f28802a0800dab03e33480560805a010006e8807e0be8dc00be0802b3f0008d080180807c7300cc0080ec049bf8012007322800e45547e0007c0800bb701e3a8805a2dd0bc001401a1d4004617604000240800419017ef880200642b8002e0800665a8680480600801421001b24826609919170000108066080177b02443c80b8511c4400180996cc002c08556fd00016c804608004cd653a0081a003c4c0016e08063c5008a4c818c08001f300f4c4801e3acff00028080051135bec08008080015b2f6030802e4a337c0090,
  0x5d87a8013e0800949147d14813408973400d6081eac70001c880060847dfd000144804a08038ff00c518801c080005308bdd080aa56b77400fa0801583007ff881d00b59580204b059a000524f317c00380b5cf4000c39097c01d40bb19c00180801d53002534801273ddb8001805baf80004068dc00018bb00b0005608050ef0005cc803405e614006668ad50000c080236b001ea880240801aab003570808a2a3d4401800892aaf00006c80240802d1f069b94824608006793edd98800c0801d7b05421082880800061080011907134100680af33000222f733c010e0801381004a70807e0513fc00c80a5fc4002e1090c8006808321d30000f880180414e8004801f3d8008a14572c002a0d4030001e0800c3118fa9c80c608098c90064b880360ccebc00760808f69001770802057457000100800133021e708006,
  0x80251903130082b008024c50490208494711c380046060c54000608015490420608024259e48002408002cf015f908062080875900d364802208010af13c9688128043388001e185c3c0006bb7bd0004cd33218001201d54400020800c0b2d46f08030036190001012dd7000360d3c74004803bb1400541cc914004e067b9000080823867000460810e08020a10009ec808e0800fd9001368814608045f70003c48006654d30005e0802f4500422480200800269006af480400800eef005cac8032080366105603080f40803d6f001ff883f24dabec015601a1f80034149d90001202169c001e10000c701d0108096080005352f83c80fc429dec001e080041931c65081e8080016707b200805e0801b4f0c7ddc81340801357003c94800c035d5c00122c5760001c08037a30016f88050080103f013b288054080038b0446e080400800e2f2827e08054,
  0x86ddab000084801a080008901f400800a04ea5c0048035e5c00020843253000058800a080064d0040a4801a08021e50079908016be5bc40032074980007008010e70056a0805a070824000877dfac003006bef400227153c80074080004708003350a7171000408611f3000228800602e89c003619c470007e8b4994004e259d58001a0802e970069d48004080018501025480986c0c8c0034119cc4022840956c03420c66f001380823fb100096082060800049047674804008009251a12348044080098f058e44803c01c4440048080029308003e5020cbd009604f77800160800565293fdc8024237f6c0062463720001808035650007908016084481f000084802c8649ec002a08003fb31ecc880780800161080028101c3b900180800cb3072ed88094ca24b0014a17c4fc009808260290007848018978f4400900803139002e9c801013d94c000e,
  0x802441059268802a0278ac0012d584f0003008000471181d0801e08004e1003d8c80a208066410011d08030c1dbb000180800a93017760805a08002d7010bcc800802975c01864d62f000644440a8000c08c5939000030805c030da8010e0e5f34011e08000e9080013d093c61012208a73c010c08268c001e1ca8c800380898580028a3c338006c08008cb2325f080300825f00018061b600012080115f00150c80240813c7900095483f20805f110076d081cc0801cf3001278801412ac70002ad12f04003a0800edb0c88c8805c0203f00084083750b000088802a0800841015c44812c0800e2746d9d4805808012d1000d7480300800427044f348018019e8400560800607003890801c08d26d30000188036083b7af000204802618574000fa08107a500012c803ec5f1d0008e08000f104922486440aa7a400160801993097680804e0e517c00d8,
  0x7946c00c0030b2c004e0787f0001e2de3d400ca08004a900e580800e080b3a5003a6c827a05a9900096114f0c004e080103915a6f8802608000ad01a954800a081d7fd000c48806645bfdc00de08000a708001df08c1c101d40ebde8005c080fb7d0010a0803c58eb68004602d2c400260800bcb007850803c0800f250dc3e88018088d91d00003880361c49fc00780e937400220802a6500a128815c0806f2f0042908188d34300024c10e3e8007208006416385dc810808000c1422314800a021ba0005c0800125044048801c356310004a08003f500d3e4806472c864008a0806631018600805408123d9002dd8802c080010f08001372bb701009a0bed1c008c0beea4016801fab4006436fc0c004806cc24001a429b68003a0766a4009808032ed0024f4800a08002a508003b90162610012a9155c00c00800071179db48026080cabb0002b08034,
  0x8271a30000cc8014080159106bcd4801008011a10027b4807e08008f50022c8801805d9d800740803d9d009140806408009d90059588026080028d0af774806a0801163001218801a056f6c0028893bd4001a26926000900800f47100100801c08032cf00172881a608062ff00568c80060800fef00aff0802831cc20008008006d303a3a080a608027b3060f6c804a06e240007e08001f7008f9c847e080399b0022f8804408099af0001c0803c08001a31d6248806a43149c002a0801e8f00546080728585c4001208024cb001038808a486b4c00868462f8002ece958c005005477c00345a9e04002a02d0c00054080758b0011e8830e080281b005f148028080074b01cf5c80020801549005f08801e038434002403656c000a0904f030000308002240acc008e080d661006cf080060800d8700240c801803974400086acafc01300802f83003a748186080b8f7004e788026,
  0x80dfab0006c0818c0849f790001688012631bb4000208002570b10808078b612f000361517a4003601f5f801360800aa900504c81e20800cfb00200883640800b290b30408018866010000c57e3b8001a08f04ed0000148072bb196000180f5a1000104df070007e0deef4006e075a5800ee0800dcd0426cc8020179ddc01122066b80024080003b05f37080680800f31001ba08072080028101196c802e0d9320000805701000e85ab9400008080064d0759b0803c08013c3001318807802eeb8003a080125f082bcc818e0804723018098816c94c7a0000c08001331eda58801e08032a7030d5c8054081ae2700009c81ee087efbb000068804821afd8008a0801e2b01513c81e6080e095000178800a080577701fb3c800c0807fc900083480723142680008080092515e7b8804c08055b70021608024b306e80030080bc830002e88080d68ff8008e,
  0x1ada4000c0809c11009cd480f06b27d400100800a1301faf4800208009594eeea880120824697001004800a080ad8100078080500c7f60000c08015c113a6d880461861d40032080b477000388800a086ebc001e08233d5000588804208002dd1d2e5480360805d3d01b498803c0800517018c60803e3c268c008a0800dcd0613d08238085afef0001e082ee080008b492d5c800c0813b8b0003548098080445100412c802e080032b3e21a0803c080002f08743883844ae7a000660d86fc001e05ba58001a080263b0e401c802808ab34007a0806367000320803c506e28003c306d30004e0800a994376a4810801aef40016080ed11000be880080800eb1001f488010080139d00a638801a01f1fc00225b51b0001a08032f900c5b480420800dff0033688012320764008408075a1003a0c80a808009ad0538fc8046abab9000180801e0b00b4c08060080003537ae8080024d7c04005e,
  0x803b5906d9a48012020a3000500800ad92b1a1080b808005119e4660806e08190f30003bc805e080159701ba3880020d0cdc0048237e5c01ea080006d03cf60824608003b324117c80140cf154007e0803fe90046f0805408109570007b88010080094f020c888002084b91100031480820802d710008a081560800dff0774e4801e0d2018002408c1900002053644005a94995800dc3eec80029a08278b1000a5c8074080026b01682c80220622e0001a0800abd025d5480180244e4001e068180001ec2740c00060800f0b025b588064080158f002730802c0806fd30002688006031cdc00184ac90c001e08d90870000208048080121d026750802a20b0e4000610e7f000243da8e8005408a747900004080d8084bcbf0003d080041b850800ec080df67000d908114106a08005a8cda840018080017b52265c8040080384b0009cc805a0f1890000e,
  0x8000fb0230a08048060e10006e01b6f4006408178d500024c801e08000d3080045d048ab10096061bcc013808037f101155c84ca020f80005a09b8fc009008071db00a8bc80120bab68004e08211c70006a4801608013373ec94080381692d0001601eb0400080800449019504800a08027b9017d00802a08000e908006b901ee4d005c08020b900216481ae080010f05ca78800c080310303f78080d20802c690188f481400557b400040800bb90021cc800c080005905562c802c01e7b400120801021001e40803a080039700ab548186d42ec0000e048644000a080008308007730331b1001408006d322106880543afdc001e02f498001e4033a08027e08002870067fc80ac0800b6f89e7c480da08011150028f0801608301090003e4801e08000df08002770ad5690008081a64b0007a88004080010fa6f5f080801287b000e8029820003c08000e9041f88800e28691c0054080283f003f04800c080e1bb000274801c,
  0x5252c004272d970002e08210290000b4802ac07da0004e08084a9004bb4803e08001cd08002b303d7f901540298e00012131a3c00a206b6280014080be6f0053b0800608005518121ec8052080040750226080b608000590d963c802e143d480038021928000a08003b9009744809e0800bcb9b558880164cd454005454150c00de08004c706e028820608345a100056c80ba1b0f28056a0802d1d004aec800a01de20003208004274971f4806c0803eef020e6c80040ef16c00841b1ac4000e0804bf1019df8805a08002d7ab0ba480100519fc001e07879800900801a2d02908880060800b4706dcd480080800ec3002d34801036ff0c000608004a314a8408014543c0800d2049574002271a7b0003c08019970174d8803c08000ef0177c08032080a793008dbc805a081dc1b00074880e8dccd28002a0800a1f00840c804e08101330002588098055b08010c,
  0x322c9801820977d4003c9cc32c00300b5d1400b4082f4c00d6084abf900004880c08fe3f800189c2028001e0549e4000c0800b11593f948030b4aa940248083c7370000bc806a737c4000ae43a58c00de0811d25001728802c082492b0001108028080138b002400800e080072700f23c801e4c65e8012001ac980040202368000e0800097030f74804603f54000e0080732b00b98080e41d8198044208003e506d7f4806c0807591005de4800c0800fbb01aacc8008062c0c000ab73f60000c0801c450019c880a211f34c0084080035900699c800ea5bc600060d266a0003c0518680090082239f0009288034080c8e7009060801201a58c001e08009ad0d0680803e08016d30abb6c80d608006b9003168804a08004fd01612480403db63c00f008365450005f480b03012ec007e080018d0226e88270266378032a,
  0x80006d027378819e080017f0cecc480ea0804dd7002ef8800619683c00200805a3b0003ac803621725000460801877000ad4801e08038c5000408807408002a5ae04c08034b27b9800480803cf100e6e88014088cdd100002080a82e1db000300800685023e108034080939500ce2881ec080648d0057f0815e0815a55001864823408046a900433c807806a0c4001e2a532000600806983020560803c4d3188000a080018500c00c800e0800565057568803608496b1000044801e1c2c70006a176e1400a408015b5003d3c802e03d578009608003b90046748018552b040044097fd8f000014800a08001bb00ee208012b9b794004abe7e2800ac4cadf0009c0800949004d5881940801b4f000b308148080433901272080500800eed00b5c08028081eadb000330804e08002337c77fc80780806403003264803602770800321407ac00ba08916fd0000a0803407d5f8008c080008b0492e08214,
  0x387fc00aa0800f1700a000801208029d5001034809678f5b000a223080c000a1d48b80338081ad5f0000e8822e07e034029a24d238001e032a0400163b5dd00084047e98000208013af001084801008001b15ee2dc802692dc38004008fe18900001880428d060c001808053ff0021b4805608015bb0023a88046021b1c001a44ed38003a08000c508005a702b405002a0800dc914ba70805008f8c1700001081fe0806ff700099483d208009f7002c30808a083331700076c80222844a8005a080058f003f24800e1625f800660d0f0c001c080a5a30002f4800e08008230de208803408003379c5be08054080021d7b8688807871a3a800181ade28001e080bbc9002d2480327340980070081848d0000d88024026d90004808001190144008006080276d02d6fc808402f6340096100001d2c9ac08014815a38003c0bf4a000dc08013c302e6f88018,
  0x1d9e9c000a197088007408027770005f0806c08246b50000f880060ccf94001004c98c0002086c63100006880586d40e80044a3a3b0000c037e38002a1060c400c40807fc0096080006108000d32491b1000210000254a07f4802a083cf950002688010080060d2acf4880866f1ec4004e01b8f0001c0222d8001e086debf00008480140e6e5400100800af3133a3480720786f00066080006502934c8068842b0401b6080094309d0d881ea080446f003bf480da08858dd000140803c080663b000c08808e1ee5bc00aa47acc80214080085907c590819801a8800032216974003008002950450c48016080001f1c26f0806602fa9c0042080023b0120c0803c0800061080022d14fa790026080a10b002fcc806408278d70006b4802a08006c513cc208008080183b08d6b08034193368004a08254410003f48010082922b000744807208039a1008f108060080010707cfb0801e,
  0x80215b01ea508030036ff0008427ffd800e0080208900e3c881f80800dc913fb5880102a8ad8044c080023b822220808a080fd2b0004fc800a03d3c80012080121d0013748008080024101c154803c0850eed00003480e20804b0d0019f8800e03141400460800ed50b6d60800608042d3000a748038080427300283c80be080260f004e4880fc080163d045570805a08000fb5a6e9480200800a85025f248004083e45f0005048006d6552800543fd44000420800265049fa4805a53fd48001409225f1000020804008ead97000060806e05786c00704b50640072088740002408001f708ae58801808011810037388054025aa0004a2983cc000c081047b0005ec806a0800fd30010e080d406fb68005a541dec0016020da8000674eadc027008003a9004bcc818c0800cc700173483360803f8b03ac68815208037030020bc800c0f3fec001008002e70cabcc808c9910340024,
  0x6a11c0296080023b0805d8804c090cb25000030804209f59400cc036b0401aa0802d4301dd608018080253d0014708014080cde50061d8800c2aca10001808025ab03e380806a07d514003607794000300c7b600012081f3eb0001a4804a08007e102279880283150a8008c02e6c0001293d9f4000602db50002a03cfdc00720802267006778805e1ad264005c08284590006f4800c0800af300c3c4809601ab6000a8054d3001ce0202e40394112d6400d4095b3d5000014803c08014cb07a4f4801233d918004624e7b4000c08002f50123548054043c14000608214e10000f0802c0801b31004388806a0803497036a7480020801979010ac0806608000e5080042d01f78d002e08002ab046ed88026080f14000a19b76800540858300032080085f00e51c808e895050001208012bf3400d48020080116300cb6c80406f423c00de,
  0xd35dfc000653168000060801867040ccc804808002e301ccfc80300801279002c74801e86b348004008000e9038268806028f75800da9c5cb4012408206ff001464801433daec00f016b41c001e08000a708000c10553e90036045f2c0010080023308002b305dd2d0044083a64300004c8064080254b01524c801e08003350cb73080c80463a000a00804c33002e2080201473a00018badbb001020573ac001e0368f000ac08006c504cf388078090ae9900001880c2c9dbf4035e08015251f10588002080023308e0f48066180000db24c78819601d8bc0008080060d00b0b480c05cf06c00282f3c94000c9ddc4c000c080d45f00636c801213231800069ac08c00240800c07018c8480440242e4006a1d1858010a0800821013694804005144400fe1595f800124a52a40040080038b04b39c80ea0800565006e40800e0775cc0328,
  0x8fb791000014801607054800bcc1ead0001e08008dd00759480040800853015024802403cbf4008602bf7801b6080d93900023c8082116dd8017ccbdc50009c080d40500194880360817a37000af4807008083d70028d48018080099b002154800c080116311f634800e1350c801aa081a62f0021ac80cc080148d003a94803008002a5011e9c801e044ea0001008005110d470080180345900048507b40001e33da7c00240800bfb64e45c81082c6ae403bc2fe93c0226080002f080006b83f929006e080292101025c802201c3f800da01d08c00dc0801b310a3cbc801208000df014118802a7201ec0050cd5e44000a409290007a03de74002402a01c00723154d001081800007080004f310c010028080035b0d63b0803e1bc4ac009a376200027008a9ff9000060814a4a015401383baf9c0084083157d000324832008000e51ce5548024,
  0x800e350010e080141b6d18000a373944000c054144003eacf3d0005e08003f1b4600c804a3e0d4000060803d73000b6c8048085382b0000dc80369b59a800d608000252c148c800208078830003e8804e07162c00180801b6b006934806a080078b009b88809204c06402ec55434c01500800ec3001a6480243cfcfc0012282d20005008005f3016b40803033ed200090081746b0005c0800437d80800f2080084106b2c48004080136d02649c808c69bb240298175f2c0084080070900371480845c9a840038086e5270000bc80180800c410016dc803c28b73c015a3b929802f4080b9cb0098408030067620006e025a1400300800bcb001c3480ae0800971001c7880120807d3300220c801c080745d00927c805a0883291000078803e7408cc00060a62dbf000010801e08024fb02ec94803c36869c00041340f4025e25abc80002,
  0x8382bd00006080a2631f8c006608021c1002d30800235515c00060bf900016c0800fe903d30881700a360cf000008802815742800120801cb50f65f4801808006790026648006080020b10f9c8800e0a94ec00401800007c28adcc01a04230800400a08d800deb7780c00140504c400400607bc02d074d42c016208089db004980800c2401f8003ed995dc00340806b750069fc801a08001390118f0805a0804f91002954804e0819d2900040080ac2b8798000824c53800ca33f2ac002001f994007e07c388000a5bf1dc005034e2cc00220805c3300beb0813e08000a312bb8c80020818761000d10803c08c4e8006c0804409000500803c4f3d7802ac08006171110d082da0eb4f4014ab0239800361f48ec001a080092f7fb5a880b808040bd0035b8804a080a1c300c104801004695c004208000710831608060,
  0x800dff6dce84804808059f3003e04806008e7dff00003c800c26e14c0002080096b033b488060085e42d000028804810949800e40810765000140807c08002ef012948801e080ed550002dc81f4db6acc00d03bcf64007808001a5b49054801e0801583015468806c0805dd7004b00801808bc5000080800089080026b0e75c10046082cec009e30603800700809ba1000e58801e0bb2fc001a080076d2a7f28802411e8e00024080006b034af881de0802a8b04dfdc82fac8d048011010d00800fa0813d810001448026088c7130000c8802a0805a01000f94801c080007104da6c804e08015d7030120806809d2181000010804c0802285045e5880380266a8004e080a0790004ac830a06e20800125ebaa4004208186590018f08030081210f004b9080080b84c0001e0eba14001818f65c007208003cb00e4d08084080022d3b5358803c1da9700168080051700cb2081080500b000b8,
  0x246bec009a0801837013818823601af9c00cc0801e8f19dddc8006080187d00cea8800608019990a657c801e1c7b90003a080259d000ad4807e08010b1046e00804a08817990000348010080021d0494f480246eb914003e01c748008202ace4009c1119b4000c08005d10a1c34803008007090025a480ea7b2400004e01cc8c000e082065900069880a608000e9080041b0120fd000c08280e70000cc809c08079ff00249c8150702a5c0080083f8e90000a4804608137c5000d8080840800727005c2880ae075c3c02760524d001e20800595154bf48082080157f1ba5a880360800f5b0011dc80da080cdfd00068880245a4a00001808150e90004708006080026b006a648018080a5dd00019480300943a0d00001480dc080ec1b0022748018832efc000e080e6e9004990800a0807b9b0001ec8050080092f00c6948342377ab8002a0800515004474806c713654004c0384fc01ec08007550594fc800c,
  0x2397e4005a019f3801500800c110106f880ea2f151c024008004ffa921bc80620800e2f00a4f0806608bc83f00001480480801b7f001abc8046080363500055880ce5813cc00dc080bf6b0003b4801a0800a970a18a08010080017b01cd4081e808020ff00b7d080e808005db0286e080360801cf9000f54801a670480001e4eceec00121b2fe000700803ebd0003c0801203cf9c003e0800b1b001d6080181af1b00012034c64017422a4440198d54a3c006408139910016a48002ab84680054080055742cc40806609fc4050000148058083169900011480200df5d403e2080060d2f9940800e9b89dc001e086efb1000058805e095b785000024800c01e4d400da080098f00a160801c08357ef000528812e0816e1700014c807809c5d400060801faf08cbf080ac080ac57002d78800c08113ad0002a0800609c82ab00000c800c852a1400480801d7d02af24810a08025cf003968834e,
  0x86a8c10000348010080078b10fcd4803628b9a800500800fd10cf0c88058080b4bf001038801a081378d0000c480ea050e700066033d64002e08004bd4421b880e0081c48d00008880bea6b03c027e09ca0c9000010821408000ef0476b8800e25684400b40f8d3401e608000490563a8800a081275b00264c8056ba281800be080055d00387c801401d77c00280813a5700102c80120b7180002c1f5998000a080194504dcf4804e082527d0006188062081569500046c800a02cd6000020805aa1004a9c80160800b990045f080d8269f4000de22383c004e094497d00001880740811a5f00038080c65cbeac007e080ab0700023881182f836801d008004191872b8802803823800204278f8011202d42c0126080006560df08814c3ed1f0007e080fb47000adc801208080db004750805408028bd005a58805209a1ef300000c80322389c0004c4599a80036,
  0x623e00004080139d001b78850488137000181060e0003803d030006a17a9240012080055d0577c8801e08165ef0000cc809808011a10074ec805808001250683ac802a023568004e08002f506b67c8032080147507b6c8801c028f50003e10159c002e080ed5900634880384068c800180aeed800160854f6100003c802624cb200036365f2c001087276c00ec03d72c024c080022d16b334823253c58000ec03ddd800285e6398002a08618310000e48008080748d001504806c0804b4302a05c80240800b990023ec8094081ad19000f548014080314b00259c80160800665012d08801e08003f1ca110c813208004b100b298802cc681e0014e0806965002bbc801e08027ef095688805c02c290002208009350020ac818e04d9f000fa04dba40102ab3fd80032080015d04c70c80b20802d9d004ef0801808000651abc80806215034c0054,
  0x83d975000150800e080021d08002650498c500703747b40072026d30002a0800f950031ec8116086729d000070802e080018508b50c8036080742d001758803808001af08001bb01d2790024080043f01fbd0805804b4e0006e503924003c02f21c00480800761002abc80340800089080015d2f0c7d0050080b11d0011cc801008088d300068480360908af300001880fc03375002d80c1b8004c6b6f19c008a08002e7314be080800800017080006b33b261002a9ef77c00100e5944001a082e8cb0001888082080017f08003a100cda5002c08002cf00ab94809a08005db002868802004be98000408085eb0002a0803c5817780014038e40000a08009fd0017dc80f209551af000028803c080bb5b00023080b4087a5e1000028803a0ae60c0018080b5a30016148042124740003c21d758000e6461d400060999c7f00002080343e0b9800120814e13000534803618f888006208c811f00008c801c0559440386,
  0x80025fa055e080040802fed01f1288018185c2800382ac6b800400800683012bb880022c5d5c003a8f2a400110080122b050da0800408281330001c8808408000f105d39080b684b0a400dc0801607013a94805c080727f00eb9c80d607921801c4067e80026a1b5bcc00180f47fc00840800a9904ad3481860966880010081e359000078807ac04a84002e08008a5001ea880a25ebce40048060684000270b460000421358800321258ac00520800a3d016710801204bccc000c08007db061ecc80305502240042080025908004a900c09100180802f0b0018c080240832d7d00028880e6080281301935481a204bc78004209e502900000c81a008002a50f194c818c08004b10e9e94813e02b3f0019e084bd1f0001b4806a0801bd700180080060800257080025f0126cd401273521000307c3530000c08000e92b6cf88042544bcc004a08097eb0040408088,
  0x800449197918800a5b61ac000c055194000208005110051988010994d28004ea12b8400660815d31000d208080278fe001f80d793001c804dc2000661f00cc00a0db0bdc0012062a900024080046904b288800808b7457000088801008019b10150a8803808018df000ea88010035b38000c08001019293108030080004fdaab108018080571300060080600800025080010707b0c1003608e7ac00300212f4004e082bf1f0004388048049f38003c0e94f000a20257dc00900803707005f9480860800151228e6081f0080494500be8080d408006550087c8800a080008b08000c711ae7d00621c5b00001e0800d1f0031dc806a34ae5004a00804121006f50806a08002bd05c7e4803801db64000c0802597007f7c80060817a8f00024880180305a80024080eab30001d0812cbb33b800ac08007454714e0800c081b0e30000a8809e08006a196bc84802801e924000e,
  0x8a66c0024075bf400020428380072156ebc007e080142100d1d8819e6317840252027ba800340803daf0466e0806637c53c0026080d159006d88800c083953900025081026b7434001c0811b2d0049ec802a65ee600054197e98007e081b451001a7c80500b5f7c00d009656ad00000c80b65a91f002faa8536c0052097a2800142baad00024081a4b300057880220802875000624806c1451ac0012120c78000e080118d2800c48004080052fd56c24801e080012504def8802c08b42cf0000708076c0ef7c000c0803cc702d45c807e08002d70374d0808c0800d690026088010080008908000f1160e79005008042f1000718803c080747b0011c080fa0803bc3001ca48092095f38008408e78b3000020800a10e78c00f2030c9803b408007bb58a24080e4a4f2180028080040f0179588054080004f9fb700801208013870c7584804e1e38400014,
  0x80043f0084e08078080be150001d080820bb35c001208000fb0800185229549001408002830073a0802238a8f40036080085103621082180817f4b000400802808d99000240800371c4ebb88030044cb8005c0907900004d21668004a079e3400181318dc019808659c0310082fd4f000174829c08002f500628c800a02b9380006b3e61400aa1272b80034080062f140be08050376180002a0576f4001608007f70f60008006083b3c50000b4801408007099a7e3c801cbb8e64000e08057b5002e48807808008211b7988807008005cf003a08841a08004cd05487c801808003d1496af4802a08013d9023730800ec1cffc00121a94500082039b04002601e46000700800d8d08b080805602e9e4006609b528019023c50801b212b3fc003a030b70018208011833fc14c80361704200030080016f1fb94080040803d4304ab088012,
  0x9daf6c0070450474000246d07800f408005570039f0801408125d1000dd8801008023ad0140e8801802a798000e0408ec00b27b1308015e080138b000e748030083d86d0001b480642a5994003c080015109663c80140804541001894809a0805e0702acc080488be210015e08c04390000448238080023b01e954819a987590009c0b724ab00000880de0804faf0152fc80fc0801b8300aa6c804e07e928005a14f8fc001e1dffd8003c236c200012080033508004bd005c0d000a01f278005408148790004808042080ad3f0001748006080083f0ef070801808005c90270c080060802c9f0094bc8006080556300aa288012082013500126c8042083c6e9000300809c4595e8000c31f230005c2270a802ecddbfe001500800683009780825a0801d7b00242c80040801afb07283480a4080007f080014b01c12d002e25b8a00042419c7c0002ac8878002e4fdd54000e,
  0x80e851002400825a02aea4021408f8767000024800c08004bd0046ec806e08008150078b0803a03714c0276080582700b370801a08181ab00073c801608021a108589080c808015cd0053208076070e240096080c613000d08800e36b864003c0868d6500004c8030080007f6c2834800452ead400500d982c00300ed014002a085e3970000e8803004af48001c0801f0d00852080500809b350044c080c008008272fe3c0809c080092303728880400fa72801e81c1a8801bc04bc40004e0800e0906343c80701536cc005a0800047044f1080f8080597b007d60835a08014a100107c80280800abd00828c80142deb3c00160855f1500004880240807f5b000900801e1460dc0006080bcd100754880325bee8c005e08030d10004c8805a0800599530c1c8020080582d000b548004080029500f1bc800608000970a0f5080a202892c00b008001374237dc824a08eb277000018806e082d43900032c8060,
  0xa90f4c01601bfd44015e080dfa3001340802a0a7dec00460800d2107ae208042021264003008022f70360fc80360804735004ad0801e186a4400487b282c0008026974000c0a05340018080015101b46c80540626d4003c5a1064002a0eabd80030ddef58009c055c6000340800ab50651a8802a0800463091a048012080105101680080f04327e00026080acf90002cc806428c70401b20801471002f9880a00897cb500004881f408005fb00928081c008002b30dc50080e42d8da80002080033b01ef648040080062b1296e4806e084054f0003088046080599f00a58481be04a330009408008cb06c168807408002332280408018080769f000890800a0800107080039700da7d000c08004270a4394807a0802683000770807608e067100003c8026d3fac800520801acf0053ac808a0801565001080812814bed00028080296f0256e0802c080811d0002d880ae1dfc9c0196,
  0x8111730001f8801a080199901dc3c804608000e3095f28803608001a5080025700c805002408002cf03a9a480060800209080062b0114190066116f7c001a01cda800606be3a80094080d4690005d0801a0800b3f014c14803408a45af00003c80a206f3f003b60842a3f0000ac804c1a1bdc00200800d1f001cfc808a03d7a8003c712ba0002860ff3003bc08711d9000068807e63a18c0016c506d0000608021130f09b4800c169e3c007a0803d73008b2880300269a8001e0802a970051a4802a0f79a8001ccc5010003c080438d003048810237749c006e08002e70460a8800608004cf00d51c803c0a460c001208000891294f0803c082ff4d0000b880101633680090080357d0063a8804e080159b2c80bc802603f850006008e4ed1000010801271bb9400b46df5f4002a08001df028010822c080085d02a288803c0801f9915fea080c003276000500253400102,
  0xb99740016084cc1f00006080060800d790c66e480240805dc7011214809009852c009c133aac000608398570004388030156a38002403d440004206d9d40030080014b0170dc807a0800257a06e28801c080476f02ef50805408611410000d8801a08006651014c4802808037df02df84800c080044511aabc800e0803bff0017908082080013908003b3014875009e0803173000a3080643b9e3800660a9b95500000c80c60802593014850802a08008bf8e2c848072,
]

theorem S0 : RSFrame.seg 52999657000000 52999657998314 0x410401041150500555450555511451415411055451155545451451551014451454555411515415450455551051451455451551455551450411451551555451451551151455455151451455551451555551551451455455551451455455415551555555451451551455555455555551554455555555455555551455555555555555451555455555555555555555555455555555555555555455555555555455555555551555555555555555555555555455555555555555555551555455555555555515555555555555555551455555555555455555555555555555555555555555555555555551555555555555555555551555555555555555455555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999656991808 0x0 D0 7620 = true := by decide +kernel

theorem F : RSFrame.finOK 52999657000000 52999658000000 52999657998314 0x410401041150500555450555511451415411055451155545451451551014451454555411515415450455551051451455451551455551450411451551555451451551151455455151451455551451555551551451455455551451455455415551555555451451551455555455555551554455555555455555551455555555555555451555455555555555555555555455555555555555555455555555555455555555551555555555555555555555555455555555555555555551555455555555555515555555555555555551455555555555455555555555555555555555555555555555555551555555555555555555551555555555555555455555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999657 * 1000000 ≤ n → n < 52999658 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999657000000 52999656991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999657 <= b) (hhi : b < 52999658) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999657 52999658 RSData.cov b hb hlo hhi
