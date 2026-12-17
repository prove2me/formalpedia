-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_52_b52065309
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:53:53.254648+00:00
-- url     : https://prove2.me/submissions/f7584088-7e0a-4ca0-ba66-ac6561066a85

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065309. Every even n in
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
  0x80017b07e54c800608002230206e88032080337300265c801e0804289001298800a086292d0000b4810e6cb448001408188330000a080343cf378002a0808b9100360c80620800ceb0036208034080004f02f1d880680c88a8000c0800e7d0284b080ac2483280044d1191000183e3c000022080644f00237c801a0800ffb0becd880d81bef1800720800283098d4480e40840f190000d481183c6024062c0814e9d001ef4800c4a1f44003a01e10800020e792c003a026460001408012df03ab988088080246b0418f8800c08185ef000870804808006f7034740800607377c007e0805fcf00de48804408021c700bff0802401e5380028064038001e0e9cc4006008018d1011f3480b408004a900ee8c80060800259008c28802a082f7400060a4e38000e0809fdf0003bc804eb972b0002a08127f7000ed480060800409b5caf0802a08003730098bc80900800a39082c8495e2,
  0x8004c1029710804c1befe80018080283d0675188050019c78001e5a22640060080085304453c802427effc001802d69400041e1cbc00d408023950058fc800c08030a3000e84805203058800a408004fd002f00801e02d0ac002a6bdcd0002a03434c0028092345100002480e6086e0000ca098ac0100002483020800b5da3f9d882d4080c317001440821e049d54001208044230039208054080059f004d98808a0800137031a2480340918b4001208040250142f8802c02c3c00004035988000e7c7efc0066080be25000a10802e0800e6b0112ec80360800de72344688044080016128748080340800f59001db8804e02d41400bc0800727015644800a08001a3065c708102080249b00c69c802c0800293703624800a0f9a800030083e77d0005a0809608001e7ad8464804432fbe40118bf2bfc01c23055680132090f3c03f20804df90083308046,
  0x60850002e080033700882c803e081c30f0003288024063c7000540801597000ab8806c188e90002208005c90146dc80720815df70001c8807e08043a900b1b480ea0808e6900e7a880060810e530004a4801a08003710040d8804008170e7000558802c080021d09d1e08054098e4801cc08000ef08001af00ebe1032c08007f77b3de882ac0802c170020f080fc01f978001e080091d001cac801c0800191127134800602b3380006d6c5cc003008053ab00054c80362ef3e00050080022d2516c0804808000d3080058f01e3510024080004f083a6880041cede0005613e7b4009a0801bf700b70080c8161c900024080110500f2a880040800709193c208012dc320c00260800989105d108004080017508003ad030b59001e070a7c002433fe6400480812f97000204800c08ec71f00005481e608d63000e6742ad4003408003050597fc816e080431f00afe0844469dbd8000c0803bf5000c00802008095cf0003408018,
  0x80017538edc083f612a984000408170db002d9c80180802f09000ffc808408001a5024d5c8044080028128c32480c608012cd2d050081b608740a500002c805a080036d11bfa0801ec0274c00b48dd73c0070080e125000384801e080141b000d20800c080011502a048801e08001cd036d14801e0aa6d0001e081ca7d00015c8008d370d400120800649037720801005a3000078080492b00081080120802429006dbc81a0035d94000c08057b500152c809409f247f00000c8006d2d0e00008b8e2900016c918cc004e08006df006f78801408016692758a080120800fd300611c8016080071300e4f0802ab6c28c007e020940003015b22000f6080152b00fe3482c408014330d7214837a080189b001f588010082b0af000888804808a7dc7000078800851021800040801ecb001b908026360f4c005e03a1b80024080009d02346080627dc11c01365c877000a20800fad42aaf4800e,
  0x806a9300033c800e0800ec3003d00800c0800301020dc88030080bb800180800985246b08806008245dd0000e88054d019500030080f265000190805a0d36e4005408031b1006224800a080468d019da080380244f00012aea444000c03f55c005202de70009e08f7af9000014814e08005f302215880800802ba90a0a48801016711800decb96ac011c033ae400f4086f2ab00017483d83da214007808000fb080010703488500387dac7c003408015f70e2fa480c05d6d74002a19c59000b4080163d2f7528801401f5a00006034ae40084244ef40024081122100016480360801297001948806629699c005e08022b7004ef081282d80800172030d5c000e0837b070000808040080290301290080200877719000040803a4ff65c0026166c0000180509f00078563ea0004c08000a70800481071869001408027c500082080782275900078,
  0x3ea300026082692f00030480040805d0b00d74c80740327f400f408002c50664bc80bc02e5a405a00800209080025f006c35002a0800e7502e240821c25d788000c0274f0001201bc34000a02fef8004408616090002308046080015108001910132cd0020080689f00038c808e8e1508000605b3740012d144680002080059f0742ac80349f30cc0006080112d08f820807a098b8400460815faf0001e080b65d84ac0016080077331900880141bcf2000ba12da54003405abdc0048050a6c00088efb94001e08b62c1000038802abd1d6c002e0801357000d988078132d38003e03a8dc0190081d5ff0000e4825e622ef00144054bb800140801139342d0080100804c15004320804808025cd000690803c13fc6804a4080833f0089108002077614001e080019100ac30800a080040704e2dc802002e9f400244a495c004c,
  0x84362b000144802623e45000602294f0005e193e8401e20806ac9000b30804c10000a30291a8802639cf34000ca9699c001e08000b5080064902b689003a0800b1504533c80020802e97012e8080b88019f000080801e6d000e0080647df5f80038284e8800460802f510008c4802006967c001c027354000e0802813002768801c141bd0005c237188001e0801e2b002504802803fd7400b408053db005f4c80620803be1010400810c080036d00478885f607decc00060803e65010bd0801c0800b510263e8807a080010708f444804008007d3002a848018195e7c0084611ebc0012138f780054137c4000320802875048fdc802e08048f7000a80806e0800e270201c480f6080cc590011c880280803b9b004fc880727e5ba400360845b810002e8801a0c4f640018c935b4003a0800223025bc080e4293b38003805ada800300f5ba8001c,
  0x801e1700108c80d4081f51100017c805808002f501e96c8060080050300e2bc8006180000508001159c9e29409e080228700f92c816e74f11000e2100000d080002536a2550030081980b0000e4802a0800251036498800c080d50b0013e0801a14357c0028081fb7d0002f4804208008152548088050080016702d3c880220801c8d03738c800208032f9000af0802808000655506e080026001c402ec080501b0099fc81d6732e68004641cf940002086f79f000098800a083cfb300027c802a08007552861a0800e28c7d4002a0223300118022ec0002a02318400442d8354009a08008cb072f3082340805e39000c7881c4080017b1705c0805208006490112d48056052450009604058c0004080089b00cdec801ad7aef80024080497300cc40800a08008590118ec8006b91ea0000e0801da70015ec8058080b7a9004c4485a60ae7f80146080017b150814801208000650aacd8801e080083309ac3c8016080011b080035503bdf1005a,
  0x480064005208001bb080030500d1890050080644f013358801808037ab0144588024081a561000280802a0897b2900002c8010484d7c001a1c9ee8004e0bbab4004e1fee600076080382101b5ac813203b310005004fbb00012d29dcc0024080045d01e02c803608283090005f8801c08006b90af320826a139014002a09ec2800482a3cd8004408008230d44e080460357b4017c04f6b40012080592100083880060800b890040cc80181cb25c00700800377042aa480aa0800bb7007738815608012cd08cabc810e0800e35000f8081f201afcc000a080f72d0010688018145bd800123e75340048080c28f00018c806e08002d70075e884020802ce300620c801c4fa7840018080003d080004773c4950026072dd0004608001d3007ddc801e081d6e7000ac8806e044494007208c7280064068ac0002c080010108006170241290034080013d08002c5010e010054081260d0001c88036,
  0x8003c7008300803c0811cbd00053880242c7140007c4dc688001a778d6c005a08001d3013ae080160800161a211c480020802db3000a90808808532000aa0803f670033bc80280801a110046bc801e0801e710b8bc080381bc170001c080539500073880063331bc00b4080169700a494801e3c184800983e2d0803fc01dec002dc357ce801b0662c4800100800511006f18806808000b5052298800608b90c000a080124100ade8807a0820d25000844803c01a4c4004808001b13f209c80100803bb900047480ea089b1df0000a8801a08004a300a9c48016091728004e0800101089184803008300d1000084801804943400242ef3d400420810189002970803c1659a800f615de0c0018153234009c08067790014dc8036032bc8025e23a8ac00bc0bbec9d00000482bc080346d002c64821c229a7c014a085d30100006080240804c010080b8800e,
  0x2fa5f400060803a3105845881200804b770144a8803228367c00660879bf7000028803a0930999000024803c08018f510ce9c80720804a410017288390080004991c6f8801e0809949000894800ea55080001008006d92a1fe0801a08309bf0000dc82581bfb8400540800e6b087ac4827c080122301778c80122478c800480430a8002a080370302ce9c80240659d4003408392e3000294803c080130d052ecc80360800089368040805a08ec6810000248018049ac4003e0800b2db7f520803a0824f5f000ccc801e0800b8d0bcf10802c844b28003007a698005e0808ee7000a448024080003d05049c80540817ba300024c810a0800ae70374d882f2241764024208188c50001d08256080098f001dc48032020e40001c1015380024080018d0a464080060801a23064bcc804a0a4c20001808d370004614322c001808000b3199fbc8138b0019c00181574dc000e02a0b8003c,
  0xb7b740028065d9c0072ae52f80068324a780252084c97f0003f4804808003d702424484d4081b99b00062c80360553a0000a07d73c002448ec34010209cf00001a08038330010c48072092ca80004080049d003ba080a27a3d24004208003d701c278808408007f7006b70801e08043370348fc8012081ddeb0000f0800c0696d8000c0800059080016f078181009e081f2050004f48030080d85500051480220857a4b0000608072080156b000ffc800208004ff0045888004085615900009080120801ad70bee84805a086a2eb0000488150abe088003603f36c0008122ec400be08005030765c080da06d8140048566224023e087243300018080a4080df4b0038f8843e0acbec003013666c00280cb51400200813d2d0012ec80d20801f4b048098800a080d433000414800825a17c001c08001c900dc14801e696630004e0803259004bcc808c083e0e300016c804c,
  0x4057c00c608000530e1dc080360805c39003ca48004096341100002482be528a50000e019bc401b40800af1326b4481940cfc2c001e08050d5025d38801c9f4d10005c3074a8005408078dd000cb0803c08141ad00080880420b456c000a03ce400068080013901687080180800509046cc0802802e6b00042080358d0032c4809808004fd022f9c801601ab50007408005110083f8800c08006a3046af0802a11a70c01180800083246f9c81d4dbeb740026d70498008e08003b3010a04814c08004bd007ccc82da0801115000d5080d2d0fadc00444201e4005408138230006ac801e5f4c20009c59e40800720832a670000a4804214410000820802ccb012a5c800e10eca0007c0849ab300004880020bb27400040802dd300081c80060c003000262315ec0046080357703afc880740be43000580814e13000120806e271684006c,
  0x411c8002a1df3e4005e044088006e08035bf0014d480ee08036370019e081e22af3a400121397a8001608016b50637bc8074085a1df00015480403872340162085fe0010808000c505ee9081e827a88002b608008c30130bc813203f75000620800a6f003f2c802a07136800160872a4f000024801e08495cd000150800602e104005c087150d00008c800c01aabc00240eb8dc00a60bed40000e08070cf000634808e0802a5f015c4880120dc52400ce2ce388004008005cf0a7628800e338b540006080044500472080040803c53000d388038153298001808026dd00180880064a260c016e08005d50082d0835a084dc5f00003481aa080041b5a4e388144dc340000fa0a7602900000c80480a083a500000c801e080a05b002f408102024dd4006282f2f800460803d7b000c6c8008080972500112c801008051a300060c80ea4df2f8000e,
  0xb4a5c4011a28a7e0038208009fd29cc04800c1f07dc034418390400ae0458e000400aa220000208029d500076c801c080076d796efc801816df1c00300800047295284800208010f302515080280c5e8000020bbc3b100000480c402ae7c000e08009a912fa188028080265301567880140805b0f001d20805a79ea0400b408008ad0135a480040801b2f050f7c801a0812eef000c888028080521b0112f880180835f03000378807880c0e800d2080416b0005c4805c092504001c785094000208030a90023008096083a32500026c8018a210f4001c0a2ccc003e080205f06259080040ca27800aa0d961c0006204f5800540809301000fe080900a934003c6954e84006007c55c00040b74ec001e0cc39000f61d85cc00720802b9904662080547b04c8001a080030100514c8060538084000a080073700c33080a4,
  0x807beb00050480141025140166144a98002a08000b54ac1cc8030080694f015f84803c0801f7b04965c8030080039700a2e4800c080187f0013a4800c0800bb90041ac800e080b4e50042b0800a08018df003bdc800c02b05c006c08173f3000264800c1a4fb4000c0848ccb000084804208002a100d57880aa52857400184439cc00a8163b2c0034080e15900033c8006b065500074085491f0002388024080273500974080c623cd94001e4e7568020220dd2c046808001850ad37c8026dae028001e0889ddd000094807e08028210007a0804008001e71aa4e0801e1cecfc001e08016451ba6f88084082e547000960807816a2b0001408da18004e19d13400220802eb1001968801a5445bc00280e0f64001a0806e9f000850800408003d7017ad8803e0801c990b8f9c805a13ff88003a080353b02c67c80c2082f47f0007c0808e080055d0107c480800c2536b0000048168,
  0x800a85006fd880187d0bc80014043370000c0800eb700e4e8802a0808df7005fe4806608000974a6b28801e080067f00467c80466fe0d00026080e98f001a8480640801aa7004884804408001fd00cddc801c08000b5093d2c80140801d6301cbdc81da08075a700100081b069d82005c4080577700ac58800a6f417c004e08003ad006ca8804208029ab005d3c80386d084400160800eed110778803808021c70008f8800c080066572e84080227e9e34005a1d2038000602978400028486d8001c463980002a023cdc004806f92400ae080035500f9c0803208005510c2ddc800408007cd07ff5c80120800071a430d0800e0801a690d3da4809c083f18b00053c800c0803f0b0059cc803a1c8630006c0802353014a48803820f16800a80226a8012cd61de0022e902504052871686c000a5bf860000c0801c3d085c08803e08f941f00005c80041af6340024,
  0x2eff0005e0a84f8700000c8122083834500025085160804423002b0c802208302bf000840800e1f9274003408000c50d2ec4805a692b9800081037a800468d24cc0042073cc80012081a95d000444803c026904004485314400407f5aa400960dce1800443350b000d80814477000c20804c522cd8001208002bd015f3c802a044c7000da0e5454001002223c002a080058f098aa8808610e3bc005803759c00660807f63005b208044080499700242880940800b9b0b0a90804e0ec6dc001408025cf000d4c80541830f4002a0572300100080026b1495b0824e01e604011a08012b300332081f6081087d0001d480800800f5b001604834608001bb080075100a939004406c56000040800fd1031d888006080094f001bb480020833d13000898801608003a9019af48008080108702371c805404786400a60806409008c28803062803800d8,
  0x80fbf300242c839a080db85000198821e080059903530c800608004cf004f108034082aa3d00097880420605c400060800d8b002118800e0b2fdc002a080065b0485a8800a08004e1690ec48026080e35f006a58808201f85400900709ec003022266c0068084f55900019c80043975b4006e1f61b00036080aa35004724830a0826a190000f0800e0dba0c000a0800be903b7c0801a083c0c00349a904400028bcbe0007e080275f01eb548046080892d0007f881040800ef9379330801234e794000a0d0788000e054cdc00d20808867006d7881d8153f1801b20432dc00423c9580007c080009708000fb0fa909001429e22000a26a82a4003403b46c000208076b50006708012093656b00002c80100895c5d00009c804802d99c00320bc9a8000413dd300042220fec00e4028ee4005c08006cd00709481726f8bc8002c,
  0x80074b0e79f080720d1c4c000e08031d502bb70802a909d04001e08130d9000500803608008ef005314802408045d900161c800c089789500002c80163b67d80056369a0c003016aeac016c09fb7c025a1e56b005e208000e31b8cbc8004055a340030023b74000c107ff4002c08068170012c4801e08003fd06caa8800c080374901ce80802a569f8400120800bc300165880040819bad001800803296c8fc000a0815e1b0000a880600a5258011008004491fa788800a0803745001ddc806e14369800a008708b50001c880843a5810007e080061100378c807a080002b0800089b5df810034080616f000d6880b408006fd7171b080127de104000608007d3147180800e02a3ac00065d9ef8009008000a708004a301ee19002e0984e1d00000c802008008cb398f8c8052080044f03dae8803e0804445042f34823e107a00001e920fc4004a60881001de08e4f40104,
  0x9050a300003c8018080030502e71c8062317050006abea84400d208004c159b038811a080744100030c82e21682a00234080122b0015488024080ddf5000450805a08039dd03dc14808c6e7e0c000408052bb005a0c80200806a750009ac801208001f300eab8803008993bb0000c88066080017f00ee64806619b080003008004b13296208024badce8000c080092b07c9c080280801d99022fb0809608012530022ec802027a24400104cc4c400560f9c58002e0801a69167b8c80a40807c19009c4c807e08008dd1e381880d0086172f000288801408050770010d081d80800685128220801808000e50104d0801e03f15c001a0800df300a780804e080393d00212c80780343940028043ca4012608003050342a8817c0803f3b0058a0847a02732c00166f57c0000e118acc007c0264b400240801b0500134480181e17f4001a0800fa305d880810c0563580024472c200048,
  0x803bad0009a4804809e23c007c180001744b23c804e08004bd003828828a420ca40042080a1350010a08046080074b023a9c803c27756c003e08001c1b5bee0803a0377ac000e46a530002e02748c002c08008510da3fc8010080468d00d9d4800e08062dd0009208012080eabb0008fc801c073194000602dd68000e932b04006a09ebcf900001880240800557b43c008030080e70d000c6080781478700036081ac3300009c80027b49c000c41b39d8002608008830030048108080045505d844847a0800f0d03765881aa5292140028080132d0716348054080796700839481a6531d300072080597500088c8022080d09f0006a8800208014a10015a4803c3e103400820800355042e288012039ffc002a08031c70298b08012158c1c003c036e0400021bfad000220800925001cec801408016250042ac8190055284000806793c0030b1f9040028,
  0x8003df00d148803c4fde000018637d500016080271900e4848002083fcd90002608030080a69100064080167f682401d608012730699b8802402d020000a080199300171c800203dfb80048080016f01a198801e02449c0046080061f0067508002a6e4e4006008002ef007634801608000891bad40815608000fb11cafc801a08007bb04b32080de0801f75019b74826808000c508001af028a1d038602532800640bbf8000cc08001d3351258808c08004692f9390800439952800320561f4002e02fd180038087aab3000028801697a73c000204050800640802d9d001ce0806e090f4ab00002c808a465e3000120801a7d0227cc80225892a800422a347401082906f402060468f8003a080022d179bd48054061524001208b3380038081354d0007e8805a27638c01503e4a9c022e0815aa5001f58801c080112d4931d0805a080667d000dd48080,
  0x7eaf3c002402950400820827545000780808c1ce7d8001e0801d391a01948028084424f000384807208041ef00cb2880ba080a9b10005dc80a80801f3902dc3c81f40800a1f092dd4841412a04c00245045b4000a081cc310002e8803c032490000ca92a680036035094003801a554001e080002b080010d0807a10040551fa0001a0585d400700b9acc00f8080146f05a794801208067cd023fa88016080c3d3000fb480020800b5d8448e8801212032c000a08000a324fdb080120800c73028314802408004e1030edc80b40567e400540a2abc900000c836c080060700348c801808001eb04aab48002080521500273880048d2b800044046858001c08064750056408198020f10020408011810ecad8816e910884005a05f0280020528038002e0a1007700000c80748d1fcc0024080094f06b06c802a0cc748006008001e7110b888114080089b1990f0803c,
  0x130d48003c082650f0003b0801603a77c0044060104002e08029f300a6808002026354001e0804d5100c440802a081efdf000094800608035ef007a60801e081b7db000b0c80064f3df8001c0d9e600014082ff65000178802808002cf08005cf009d69007e08012fd00ad4c805604abc0002802f730003c080872f009e28806e03f2e402b20808af500063881201247a8003c08000490a1380802e080366d00a344801407ac5c004008004c1b255dc803808007137d51e482d0082405b000b6c825e2341300006080002508001a39b0dad000a08010730573f0808008065ad002390801608007270cab0c80780800b570014dc801808001850a60bc80240801cf90f9c5480203cb924000a0abca8002402c16000360800761b10b4c800c080385f0115ec803c81fb1c004e08095b90011e8801e08047290433ec801298cad8000c080206300ab3080ec446798024a08031d5011e5c80560800943004da88036,
  0x806c83003d9480060802bbd000598800a08015b50538ec801e0806f4d01708880140802aeb004ac080c0083454f000140803c080018508003f501f2e9001e08006c55d64fc807208004cf005978801808002b3019c8880a0080bf8d000318848e0800c2f0027048276080040f19a11081201950b0000c0807885002218800411e650006603fcb400660800745288708803c08003357c0d40801a0a6214003603a4e000760547a4001e031218001e1cdd9c00361380900060080031d0b3d3080120809b6f005ea4803608238000500801dd70825208064075168002608057130018c480280805273000ce4803e08015c1003400804662b644005c0804b4900d7d480400801835001b0c8032903cb8019c0d8360039c39fd98010209cb1b100000c81e60800107079fc8803e04379c007c18909c00261f2cb80042080025901e5d480d208087dd001010801e9cd9f4001e4f27280018,
  0xbd4994004608013910d2f008054089790d00010880081541080078547118000a080024b08004810158050038080d5ef000bd4801e0803e230011d8800608641c003a08001610366a88042080464300390c811a08004b1d26ea080a20e307c027608000714638f0810408000e901b3b8825608000ad08000b312aa3500c20a9688001c0800025080023b2283c1007e0778a400de028a2800320801091005b7c803406465c005008145430012c4801208006cd008db8801e08000e908003590890bd001e0b86000030080496300f56080480801c5512589080121f2c4400640801c73001344801408013af026d74802eb0ece0004a090251d00004480f601c460015404399802e8080366102d768819e0aa70c001208026dd0520f8800c17265000980802b3106c800807e4cf87400b2080062f14b26080060397d4000e18621800165f2ecc00681f445c007208ba0800d8085102b0000988012,
  0x8020270ecfc4800602745000380801db7001ac080280803e8100081080a408137e7000bd8800a16fb54003c0801d9908e1dc804a02eeb8008812a9980038351988001210a38c0058080259d00189c833645685802c6080045d57179c801ccdb84c00300800f6701b71480388ae56400100587dc00120940f0b000030800e2ded4c000c08c44b100007480c60801d710056f0801635f96400800570740028736f8c00083d97bc00a208003cb060da0800a0382a40006088b45d0000c080861b3a9c002a080f60b004a20805e06339c003201a240002208210b500015c805c08000f122419480f008519d100007c806a0804f7b0152708018080eb9d0029a082b808992450000f0851e080298f000b2c80489051ec002404954c00ba08047fb00b00880226a010400960803497000558807e0804c0d000a44801a081ec4f000ed880160823be700027c8008,
  0xde02c000603a12000360e257400285c874c0024697d34009e080391d0372e0802e08080f500cb4c802c080006b08001c105fbdd00ca0800dcd0029e880f608424f300003c809008075bb0002c480c6080004f080005319674101b808eab0002828a700006e0800a6f001b74833a0809c490057f080ba03824400260801c73023bd08010080023b0085b0802c0804561021c68802408004c7080055d003df10072080ee630056848064080069d01b894800808000e9040e34800a080007f080028d08e621008c0880e19000028805e080065b02e77c803c080142f028ddc80080800511036f7c802e2f12e8003e082253b00024480300ab7f400d20208b800b80801b9d15c1c880a2a7d0fc019a0800f5b05a94080720a3bbc03540d8be4019208004cf003c70801006e010008c01a3c8002e0803c5303554480240819f9d001c5c801e5a3f4800504876780136085e44700012c806608000890469e0812e06a7e40184,
  0x80078d00296880344dee9000480800371005b80804208001af1d3e2c85460800175018c9080260cb49cd000004808e0547680002086273d000164806a08000b508000c70166510006080138100162c80420800059060ae0802c1400d800180806ef90006c88082081d77100018c80140200d400640bda14007e02d2280056085c27300008c803c29c3a4000a022dd000200853371000170801644004c00140801d35001e1c802208000df080025905efc900683bac3800e4080480000c08005f36315f8874406fb20008e28dc04001808003d700636c80020800137080013922f3d100167322ac00020800f431457e08010ae024000a452d9480076574d64006e0825f81000070800c0851a330000888010080bcd10065b880540801f01012c9080680802717065780804c5718d8007e6464dc000c0811a40012080274d079d10800242db7400108a8ae4002c01e22c0024,
  0x83c65f000138816e0816d2900054c8042081da0700034880260800f530025cc8046080025f018900805008005bf09d060856408c16c7000038802208000ad61e30c8078badfa4026c0800a2100248c800c01dd0400400638ac0002080089f00b090807c08002c50165d880302661a80032084a99b00005c800626c7e80048080007f01d8a8800a080094f524e8c806c08019b501c4ac800606a5600008089d8e90000b0801c0be578000e080079d00e234802208002a51e73f8800c080085d0ab72080b40813ccd0002588030084d08002402bf5005960225d400280197f40006168d98007a1ed2a400840bd2b4030a080009501b85880140908900076085c9c500003c80020801d87092660801001da00000209fb140054084040f0003f4805a08b8223000020807e0800e753dc804802205ce2000240800251456d988008365be80018444658001e0507340012,
  0x3981fc002a08001fd080025704aa61002a0800199080031d021c6d001408f56c00580801d530023dc803c080004f080014b3ed655076e0813b2b0001208038a328b00022027354001404ccdc0012022ba0000c8bf118003c5d8c30000c0800b03008d88802808009ef01726880560800821cffd64800a080061f01ee88802cd083700004b5d208010e08ba99d000024803e3aefd000900803a2701a7b0822e2f582c00a606f7c80002079d9c00040805029000c3c802406480c00540811f8700017481460c89600072080460300041c822e08a5001000020831208014a100191c800a0801cf90cdc68805a08004ff03f3b480b0091728900001c800a06dc800012080ce5100039c808498343c003c0801efd001cbc8014206aec0024080038f178d9c801682b9c0004e0807e7d000bf480325a62c0001607cd4c00020801afb01957080ee2f694c0012080644900a9b0806c,
  0x800773076cf0808e1da9e40038083b04000a0853a7d000030801408c51800340800edb5415008044081d3dd0002988024024b500054080163d0f2428802249e54c0006021798044c0801613292c608064080040f005c8884880876e8002e3141fc002c08013450634cc807e0802c35000548800a08026b3004fbc80540855981000054800c080575f02baac801e0801ac90009d8802a1880c4002008001b708002ab068ce5003092e6e400160802db5043728801808003fd00dfc88042029ab40024082e62d0000b480441761d4002a6059f0007c0ced78001208001a500f4448042080396b01593080060800773018b9480140800f0d0044bc80100470f400b61a74f0001008040250044108032080030508003d700c0c5000a080571300aa58800c080003b08001b11f1d0100781464f0002c14bf78003c0873297000040804603144c00060800e27001158805c03319001564c9a4401a8,
  0x80b26d0004c0802a05f294002a08417b30002188010130758001ebeea5c0056080138b00449080f4080597b00817880e60d64b4020a07faa8037e136184011e0d5570018e22ca5c0046080013dc54408801a38e01c002808039a1001b9c8062081fe13000d6080104b9780000e05cc540034035f1c002408000a327b76c801808032b70015fc800608021dd00a1b88014080120d0543d0805408062210087388012080c39500065c803a113cd000300800b5100d7d0800e9954dc00640b1cb400a80800c2f31214481200d55dc00b60801697011d5080d635850c002c8b44f4002203529800de0248dc031201c9f80174080ca93000840823c040f280012080f7630001dc801e1dca88000c05b150003c527318007e080491900067c803a087a5930000d880060800be9007aac801a08105e90013d8801608002a10079ec8026,
  0xc1926400060822700010a373d000060800257da1f9c8068171104001c59f55c00f00376ec002a0800ae70014588018112f6800541c581000a8080337907602080c605a39c017408009f501c1c4810408130190024a480726d64c0013614895c000675a4b800e60801d710022c48018ab1cdc00060801093162c408040058a40006808041ef0150d080423b55ac001e0800c7304edd080108650b0002652746400100800c6d001f4480263db7e8007008097f7003fd881f20838aa70005f4800608292c300055886f80814c750000b8800c081636d000b00801c0800773105f488012091794005cd83b740082080d0a3004ff88024335b200078080089b002a90800c080102b001518800c0800ffb07f3808032080041b083f9c807e04f120000a0800581008f4c800c028adc006e082ecdb000208801221bcbc0028080004308000f1062e750032,
  0x46a54010c080065500ad3484440623ac041a08bd81d00003080300800295080430803e0802afb01bb24800a08007550a1460800c59ddf8000e0808335000574800c0801da7000974803a08007db01242080b0081941b000800801241dc2c000a08010af004848802008002ab00a3b880240800133039940802a113e840034c699fc007e0800185340698803e3d3c84002a239a580006084964f0000dc8046080011b0800241027ba1003c050d480002084a0270002ec80060b6da870000088100081045d000dc8801424cb500130d1f9100192080201100099c80200df70c02d6062e000294212ee8000c08001bb0e9840801809dbd0001001e0f000484d7d2000300801c81002580800c0802e07003e88805a08003ad2131ec806c0833c4000c080016137b924806208008ef061d00807c04d568004208358e10000b4801408000f103030480c62aa19000ac0807f13000258821e,
  0x412884012208ebb8007612336c0024064ee400ba073350004e02511c002608000ef02d98881d49ee1600082464afc00ae0800d4f00a5c0801a22549c0052ae733800020cf4940030080a6cd000a3c80223444c0006805f1500072080127102cee48066080142f00c8c0819e026cd40400080da8d005acc802664953800dc0806d3f004380800c0bfa48003e087ef5f00004c801c080002f0882e4804e492438001408000b3073910804602a51c019e4fa41800620800ce30013b48006649bf800881adc78009c080001d08002810a61d100180801f4b026220801408001c100dfa88040308178001e08d6b4005409a35c0020080115902a7b48064080d37b0011f4802c0800d0304742c801857a384000c080baa30014e4801e0a54700060080149f00c7108012432dc40006081489f001e808042255c74000c,
  0x22c2000260801a7b0008fc804808016130040dc801e0206f8004618741c003c7d6db4007a0800c9d0056f080040802c17000f4881460800fd90237f4805a080259f00c5688078152d38023833b86800f8040bc800dc080002f2ab700810e03bfc4007a474f70005a026bb400d2080049d0045b882220252940028080c0bb001e84802c0812a850002cc80580809a91000b04805404cfbc0018080444b001a34807a083abbb00005080460845e9f0000b480aa289010003a0801ad707c14c80480444e400ea01bd98003808100b5002878801c080156b041610804208014753670ec803c0800c771ee034809c28745401ee080240b002a408036080ebab000e5c801e080e80f0001288028080008b08000fb024d090006405f5400181cf1ac000653c880000808007f7125c3084845c95c801380bd588001408007d300893080487264c0002a06d3240028,
  0x800115bce4b88078080329f084eb880680800e21267f388072080e2570001fc80720810f570009a0800a0801a6b00d194803c086d2a10000fc8006087f48016a08059f500076c800cc904ac00523a3ff8012808bda85000028800408b925500006080420f06cc0012080103d0020e88078037e7801ce11cf4c01862a8460037408013c30010d88012071f2400701319dc000808016e100424c8010080003b080038f065bd5000e0801ae3001768801e379fac001201c138007c080254b024870800808018430128008016061bb4001253727000b64a221c004208001fd024040806c080010fc904e88070135c1800aa081a4dd00067c801608009d90033a8800699d44c000608057d30005108068080011b021c2084840800b230014888366065eec00600800dd30065048026080024b0958c08042080cdf100860c807204889800160800133d369a4801208225550000d8802c08004ff0053508028,
  0x80062b0a4f3880700800161ac6968803e152954013c080033b198d2c805a4e525000082ae8c0000a04193400241a927400440800f6b04bbe480580e4534002001c964001edb33b0003a05bc5c0108083211900033c8068438574005e08000c54deb60806e08030d7001ccc802a0af1f0006a261f9c019e080026515c4e0840a04cf24007c0811b3100090c823008003130c6254801008017f314820c801e08001eb00d008803e08556870000dc80120800065037bf88016b7591c00802a706c009008008150fbb3c80242445f4008e0800abd054d088012080025709ca5c802410ebac003008434750003e4806c08032b3005154800e080ad450028488006022a9c002a0804e8500579880b4080d94f000bc084ba080160f1fc1048020080f5470033c480240803af301c21480360ae1d83000008802e0650f4001e77574000ea08008cb045c9c801409c884002e,
  0xbfb2d800141fb530001e085cbd300008c800a08009a906ac20808c06e528000423f88000120802605001524815c14b91401229376a003000802beb0018a080340801d750ddce8806609d3bcd00000c80f208062530043288060080491f006b0880400800f7f004db8805009966801da299d040048080025906cb24801805015c00220804c3301dc10805a08013d500714c8006499470001a08002e318ea34800c459bfc00be080024b3d58e880c879c7a80012080050900d5d480280809665000924802a397d70000c0880ee100004880300804fdb014e98801e080181d0015b48006040d70007209f0540002080038f04aa288022cc6114007832cf34007a0eab0000ac9c0fd800625ab93c00ac080024100bed483a8080861700060c83260801bd101d6b080e40800c4100e1888006182bfc002a9025b8000c0800ad90088308010365430005c,
  0x85e0a00064080151f0030a8804408005db0038f0815c080016f678b08832805344800ce090dca500004c8088080006d080008b03a3a502d2c73858003407e2d000069f3b34001e080001d08002950b1cd900c80240b800eec37e3c00180804dcf001164803e6522b000a8033620000c0800647004d7880308b2538000a0802b6d00087c800601a17800240bb1400086083e9390000c4800c08006830c614c80220804c15024ac880560d698400900807ba9012fc4831608019ed0011a080501009c000b8080b7d10003f080b60800bcf0429dc8064080c173004bb4806c04056c00aa1fa1b000046d65a8004403c0a0007c01f9f8009e0a0bec0006629420000a933b1c003ed53c700072088d5cf00001c80ea1f27b8017402c330025608099470040a480180809e2700264c80320b335000480800043052960801c080038b006a9880a8,
  0x801105259b80801c70d868000606db6c00306b0004015e080045d0747a08286081a35d00026480d40801c8b03beac816c0802047051654801e080aa390002b8801279a454003c032484005a0803925000ee880c808009fd0b60988102124094003c08020e304ec6482ce080018d013f2080142610f800540801e2b004df08024080440b0037a880240800059214000801c0804bf70140e8801207371c005a1ae7d00054077ec8000e080022d02e0fc8040099a0b300002481c208015c1000d38835411fe800008025ff0001008000ad08000e32d9d51001a3e7b440024028b7c0076036648002c08058f10251b081f6232ca402a608000a766c828801409bfb0003c59f55800643f3750000c081de6d000b28805408002cf0507908020265070000c5cb7d8004e08041ab00067c800408000b302d57c800e0800c830198688004080bcab00075080804608700018,
  0x3495c0038315254000a0800565283818803c01ae500036081d2c10002f480440800b110e134480c60801b5900ee70808e080421f0031d4806630b1180008080245f07e968805867db0800ea080df850004448050137c7400888e65fc00d20666c002c40e03b8037e081047b001ca4801aca8058000a08218e70000cc805a080027748c540800e08018ad27814c802a0830cf10000d08060089af1900005080124d79140048083e70d000064800c081ee170000c4803c194774002408297d1000194807208006c5003fe080822fe43400240810763001b5480920804f85001330813608017a50011c4804e29bc6800261afe3c000408581cb00005480260242d8003c0800c950060b0801e197ad4003c081ffab00011c804608000c507aaf080320240bc02821e366801f0080571f00ebc8801408054e9002c608030080033b067d0080420273dc007808015bb11be648006,
  0x28fe8008208023f900177c80a426381c01b42688e4001e080003b0800089337219010a045f4c001208fb3ef0000108010043a70003201cbd400940801da7030414807e085b44d0000a885ba08002bd0060c4800608011452220b8807801bff800180dbf58001c1a1f9000080343a0002808006d3213db08012063504002a1e45d8000e0c8594003a081c83d0003a8801a087915f00003480040800de7188e4480bc06d63c0012c436d0002a0806949001c34802a070fe80016023b5c001e08004b1007c20802408848d500007880127699440020058264005e09b801b000018800e08016cf021d94808425d974015c0806899000b0c81c6088546b00003081160801a4d001d9c803a080235101f65080e60802f510a813c807829ef6c036c0800aab10649c8072500218000c02c0600028080018d01bb7080e45c76d8003c080457d0097b08042,
  0x34443000c208816d90000ec808408d156d000014819208044bd000bc0807e0803e570026b481e40803ba70003b4810459e4d4000c08000df021974803a46f6f800064440cc00063c81f000b008033f1000eb0801c858e5800a20802755006aa484fa724880001001c3e00020076460000c080092301cec88040a6d3b8007e0224c4004e0809f8f0003308038080202700f38080061029dc000408004b1003e7c804223f47801a40b862000900800115010380823015032000164e0c3c002a100007f849660807408050450120f8802e90a38c000e21af40000c0806e0300b3d8803a06fa4400e01bd5c400420800049080017b64ee5100c00805c51001db083d808218dd000c40801c080c99d000b288042bd5c94002a0309300078080035b006cc0800e374edc0076080494500040880508a52e8000a085e3c002608111b30037788090,
  0x7960dc004e080170f006cc880602a8bd803a6080148d00390c806608000290800061b2992100ec01bf58015c05f89001740809f950002a8800a0803bff03cfb4800e021878003c08a6e4700008080300818bf3000860803a0787bc003c082ec09000924804e0801ae30764b8811c0e0da0004802b670001e080944b00380c802808000c519ffa480420800b93001a408012082a8b300011480aa060ed8001608002cf4a10b4800c080004f033f84803008003010e552480080819def0000ec801e02fc1800060813ad70003dc80dc08073ab003a8c83a8080064d1c1a2480c64204f801501b1f3801f2bb158c014c0807a11001f0c80ae08000a33f17c080060d12b40054101554001808001fd01e4dc8012716d08000aadecec002a120ab0000208e6881000074806408062d5003894802c080993b000724804608001cd01e2a0806e0878ca700002c8018080038f009b6c8030687e8c0022,
  0x3ba780038080040900b9a880780208a80010043e78004e0809ce300150c804e072d80013a0805f11009f048046080007f17898082540800089025cd883fa275dcc00505b439c002e049e78001224b67c0026081156f0001b8807001cc680006d5defc0050080181d0f286c804c17d54c013e1461d800260800827034a6c8016a2bbe000380946d000f61761ac00780811aaf00122c80ae0804783004e5880e2080003504ceccc04208000890395d0801808006c50264c0800e0814a0100014c8024082e3401443027a40480080042d005ce48076080236b033858803e04e7dc01600803833000f0c808c08b902100002c800a080026b0b3400800c052908001e080457f01d37c80422d51180140a74928001c96d770003c080007108000c5021979010e09e70c002434b48c0086080332b00077880160818b530001a480200800c25299d4c8084,
  0x1f7d28001c06f900002a288d8c002008017ff002f14804021dadc0002080161b022628804608000fb02538c808c080402b00580c831e0800b65092008800408000b3013e008030ad4c6000960800e950010a4808a080015bc943e08086080668b014d948064080701f00599480c00800f4700147c81800803e1d0027848002aa8318000a030174008a081ecbf00066080680800c5f0287b080160816a810020dc80240800e5900c7ec80141a8ccc0054080058f04382c804c0ab1bc002a08d155700006080140833d9f000718802a08ed7f300002c8078123adc00540800e21001c24809a0a82b800921cc70c013603cc7801aa0800dd52619e4800e02945804f6b2e4bc000208084050003e8801808002390c0848805a0800ddb13b9dc812c69658c0004080568f012ce480d40233840004080d991000114800603478800080b2808004008001bb1da978806203d7d4008e,
  0x1f270001c080094f070608800c066e400018080a4ef001b90803c08317800cc0800083028f80803c0800dc70013f8801a092159b00001c81260800f0b185e8880880592f8024c08001f3082fe08014080016f04d10880100800455023bc8803205b15400ca0fcc60039614754c002a0802a4f00b5e08066082d18700006c80b4080f8590041f4805a08009a3082338801a0857f8300013c80100807baf001cec803275358000b40800bcb44dc588072925774001e2a9d28005209f72c008c0805ced0003d4802a027ef8005a0dfed4000616b3c8009c11ab500060054970003cc31b58000a08061f100038480088605dc01382b195c00184c979c023e080011b02a85880c805e978003c0295f0007c9a627800127c64c4004a080018d00a7c081500806b39012b6081200800a490255a0801008160b10006c080120800bb90016ec8032,
  0x800407009718809408000a308001a33742b1009208004a304d26c8162080438b0013e8804c0c2af00018c633c000860803ae50531dc81921c349001664984ec00060802fb300f7c880201937c80012a098dc00104a145c004e0824f2b0003a8825a0803095002ad481ea08002650880b0803820f62000300845449000340803408002a100bce8815e1b05e400400a3b54000e191f00001608020c308a87c800c186f240024080138b008b1480b608143950002f880be080085106b27480180811069000c3c80320dd6d8007e04ad4400f008d194003c089c69b0000648066031e3801560a7bcc002808119ed001e54804208045c70409988170c56d28007276de840214083008f00071480e008d7cfb00002c812646d620000a112d64001208033eb00331880260bef72500000480360868eff00007080068c34040004080366d03fdbc800202f8d80024,
  0x212514020608063eb019d0882340802173013fd0802e396a44005a0801e2b0705c0802408007e1002448804e08074b900071480080800d8b2ee9c4807c081f41500015c809c0800959002094802a0803eff000cd880120806e770172148008080334700c7048016080073700bfb88014080399100d340808e16eec400060832f390004f88014866b30002408008c3020b8883641438200048080b69b009990804a4da4dc00f6080195107ba3080100802b6d00483080aa08013df0071d4800c99821c00a82555bc001203d9d00018322a60002a08002692774e48064183c6c0012080c4cf0057608006080184309345c800c080365300111c80260809fb3000fb080ca0cb46c009803d37c00e48e3b7c01ec080a2890015ec81660801357006540802a0819e670011ac81ac08147dd0001cc805a0800d0f0114e080820800257033c84805408049b5010ac48062086810003a080b8a5003b4c80129795a80020,
  0x269b802d003d36800180807d03016ae880980946b800400813847001e48802008056890005c8803c034c60001840a27000100801241357870801e080207d00120c80440b45cc000620624000a0080694900180080088a9eb000600800283059d7080182d650000be0e7f0c002623bdd8001808005d10a5e08801008004270c02888054180001f0993c0800608012af03636c805c080bd6b000754803c5ac5cc001e0808af100068880ee082719f00021c804a0811677000218800a080dac300581480300800305248cac80560800ae500dc48815a25043400bc3158fc037002042401ca08081190003988004080103f456c90800e080038b004424803c0839c890001c480063bd6d0002208026cb04962c801a080125f08fde8801e08009710221d48004080a5e900072c805a080024b0220808014098ab8001809ef68003a21618c000e10bf8800241b20b00046,
  0x82e82b0002b880080f8e28009c0800175015a00818c13ccd803a0081855f000408808c0307d00034081ec07001908801e082b31f000324805a0819b9100076880080802573025bc8800a084e94000201af30001808003710d61608010300cc0002c08041090139288096131ecc00d808a36af00004c812c0800059047e6c82c264a730000c0815aab0022c8802a022b84000e092eda300003880040815b89001620800c0e0898003c043230003c0800199080051b00ec8901c20b4a440008054104000c0874ccb00002c805471ca5c000a2ba5500018278e80004e082be6b00021c8026c88aa8021402cb50002008003a90149308096089024700001c824a0821553000450800c08024190071e880021ea52c004e08000a3b6b4a8805a18df1c00120815e0002a0fee840052081d5670000a88066089e779000024806c5ae5a402a6025d280030,
  0x5a5f10000208ee5df00004c80460800f29287dc0803007c0e0009808071c30003d0802808065ff018720806208a63ff00001c813e73a32003f4a80dc80042080099b37560c8038080065503123480040b8974001e01aa00002c08000bf08000c50325b90028080006b0800071c06799006e0ae3a400c0080cb0500050c801020772c0318b53f44009208064a30013588016080059f0268a4803ca6fe3c00080f0f2c000a0800071080020b175bc1001a08029d5005b0c80540805ed900037c80a0374c64009608003f577b4e8801a088d10f0000ac8120898814006c08005c90200e48046223620024c1b1b780192060fcc002c080060d0b027c80041aa3fc002c041cd40046080014b0257a080501ee200010c0800a6f001f68831808001850181f88002080074b04dd74801c1658340026448270001603d23c000c65de7c0056080035908003d10076c1004e0808fc9001d3c802e,
  0x8056f30169488082080162501e39c81503245c402e801c53c01d6082736d000248801008117ef0044e880140800883026750804008003292749b0800608480c70000b48032080036d08006410064a1005805cbb0005c199c1800cc0821385000260817a03adbc010028074c00060808db500daa08050080031d20b9c080121ba3c4006c09793c002a15d45000c60803b5900094c801e080060d7450188034080003b08000b503c541007e02ba7c00683fc584017408012310123c480100250440030a4d9b400a40802851000cf4800a3f5b50003808058ab004dc08082022d4c002408000c7080050301b7bd0042080025f00f69080120800a75d3c07480cc0800d8562c00482120806b590080b080ac080017f028a8880a408004cf0045d084260a44d40012192a00011e0800fa70052d480320806faf001e20802208026c3078b1c803c08001eb0dec6c8038577db4005821e2bc000608007730065588054,
  0x2ca128008a2236dc002808001a5934e5481c20c0db002cc1e13e80060080014b0a9bc8803c063e20001e080082376cc1c800a0200d00086966bd40018616ccc000404a16c00920801b5900ba58803408000e9a9d580803608009a90061d480243576cc006c082c8ed00039c80420810765001290800601c3a4006e080006502ab98802a738bb400120822dcf000370808a080411100e8f4803608001d300d27080e20703ec010e4840b001760209bc04cc080021d1dd774800e059990007e2492440030a6bff4000c080496d00e7a4801208070570003c88016081281100120c80682d751400305b7a04006a08024cb00c9d88006041d6c0012080189d0172f8801a46055c001808054fd002374804612b59800e40e8260000cc0bda800201813880024080635f00064080900899e1b0000e080a6021174000e,
  0x83588d00009c811a080059500ac3881fa08010a5086f9c80520805045000a20809208000c106a44480a20de05800760800d690043d4800e0800f6b0a17b0805a080207d0039648048709e4c003c55faec01b6052df800240800409014900804c11293800962ccae401409118f4017a081bd7b000188800c08138b300167080100deb7000201c99700064c09048000626e554003c0800ab50836c4803c3d3194007807c17c014c0b1e2c006402aabc025a18d628003002aa580046080310300cc9c808a08c3cb5000018801e09822c0024cc6b6400380859b610000dc80280a1d2400900800b2d179874800608000650ed648803c0844a8b0001e0803202f044009a08c2c80018080007f02e638802c08029a7057680803c080062b027208804e080042d004e348052376548044a080a39f0014dc80261a2978003c26d610000c,
  0x2ca74800640800a6f1e231080060939a69000024801e08000c1059a78807408032b3004060805840e450016a080107900224c80b408008f532808482102e940c00366247e8001c08142370019508018953c40001e080fbf300114c80183644f400380b3104006008007e1001f7c853a08f579b00001080060801b550016648010538be4001210e4200018096217f000030801e01f854002a6e5ce0009e08191690000ac80de0363b8001013a178005a08013c319a85c80120802a1d006510804a0800b93008ac48048080746b0034fc824c080aa17005e7c807032d29400060830c11000168803c08053ff007ad08012083fb5700050480d21c9938005c19d930003a0800fd100c5f48036080092b01f17080c67da99c00d2080003b080028304218102dc080913d000c48803e080164f09b2cc8030021434001008000970300b4805c08000a708000e51285f5000c081565900325480060775900022,
  0x80e2ab000c3c816803978c009e67d6b0004c5564b80054432930012e0800463063a8481780802197000a148102080005303d7a08078079350006e2fcaf4001850bf6c003c43a4dc00ba0803b1b005b7880220ac9ec00b4231eac0210080020b08002ef05580d003208037a90007a8800c34ee90007e080028106062c8006080cc2b0001a8812c02f2d0013008026b300105081e20808153004ed4802804dbd400300800d81028fd4800231c01800400916e5b000018802c080015d0eba6080a00800c25274920803e4b7db400460805197004218806808023ef0022a8811e0811fdd00245481d602ba20000c080358f001168801c080026902c7908020028090001210a6bc0058080030100621c81640c28fc00885bb774000243b5e0006027a5e000ac08107c3000438806c21c1b00162228da402c6082439d0003a0800c39bd280018,
  0x8012b90a33f8800e245bfc000c080edf100233c801207ff10005a046d14000408066290246cc805c084430f00004c802808000c702a8c48054081cfbd0001ec801872515400743c439c003679b0a00070081f49f0005408074080551b02ea68805a080395b05ff8c812c20f13404fe1681d002b2080b8210019e48010103f8c00060800061080010159e5c100440800d210015c88016083c94d00003c80b6080050902cc2080060803001000a848048332f0c0040330e0400901305e4000c08007370fb52c80180801ee3005fac804eac6080002a139524000e96b2f0005e08006a378015c8042991e90006808002810119008012081de1f00051480400803ae501968c80060303900012081587100015c80d20c6c1800ae080120d00aa1c80324fde78004c07b8d0001808000e50e5800801e0806e290034d480128b79a0001e0800a1300f4ec80120802bbd001bc08042,
  0x67daf80030079778000c08042e3046a80803c145298006408027d105634080180800f5b0014708072b3610c002a899778004e01bffc0186080085300aef080d40523e8007c0fdbf001d6080034717c33c81420800139023fa0823c0819a27000098811402654000040df398003c01cec000bc1a439800cc0808cc500ed5080780800107012ec0805803e130006c2ad938000c06c4200002080103949dfb4801c0800029080026b0ed8ad00b404e3fc000c1203fc003c0f3924003805a9c40036cfdf90006a080015b1fe294804e0800d0301bba0802a08099d700747c800c0801bbf016cd4803e055f18000607b6740012080012508001cf0a9e6900ae081aec10009648256080001f097e00825a0802e85004c6483c008008511b5b4c80b204e138000c0809517000b10800c08016d90030a88090082588b0003188024080067902e83080aa08026ef000ea4800a,
  0xba48d300000480160803577008778803e080251900151480280814fe7000264807a69dad800240800329119a408076080016700d1dc80065b882800300801b23007c6880920800fa10273ac802e080b3e10011b88012080052947e644804204494000420808d85001f74800e08010c932822080bab8fa3c0114080545f00035c80fc08005db0cb7f4802a1567b800a0080016f00a2d8801e08011ab010164805a080b82d0010c8800852191800880804db1027e88809008046b1011b688024322c80002a0800305645a1480369d554000060800a8b0083f480c00509640012080692f002a30801e451dac000e952a480064204d5000240801d87079338819a083231500010481fe04a12801ce1ddd4c01aa08011a7000cb88016080008b03a2b4801e08005db033ea0801240050c00181ff5e4003002718c002a0800f29005d78802a849bdc00440800cf75b849c80520807381003fa88050,
  0x800493004d30802208073bd0011f4801a02834800404492f8002c080006b444c808052080085f3538ec80de05652000980801f970027d08162080b3a5006ab482640803b5f00b84c80ac05e44c002604114000280e3850000e080069d00272c8030080014b0176cc800c01a714005e1e072000240c0e2800540802dc5062a30806808118c90018a0804e080287506604484180237b400920807f190025708006080260b012fac8034080571f003294807808825ef00002480300b6634007208006ad00af3881e80b6fc8012a080048b18e55c816808000c508000ef0f1285000ebdb69800640819a47000bd080ae20676c001a08000df0f9f20804e0de2e4002a08008a508d6b0802854d1a000383ecc9000ac2a72d8005005bfd8000a330fe4007e080f0bb0006a880980a9e98012608008f500209c81b40be4c4011604f01800b408042b50089f083de,
  0x8977b30000c88004080296f0006c0805a3cda04004e1eedf0002a127bb4003008001251997c480301a591400ea05f9b800140800281025a6082380711f002e20801a4d011d3c8096080012503de00805006d2e0001c708948008608008f90f5e0c807608000c702de10806ea8a73c002a0801ebb000e0080420800b110bb76c804c25eb04004a08006bb6423708226080060d012ccc8014080a2790001e480540843ef50001b4802e1039f800380539c800240803277007ee08022080013dbe3e2480500cce043000004800a0800a3100f798800e0b39a4004c080754d006d5c852e0800083061d28803e442a4400060addb0002408007e119fa988024080001f080007f171b010052081e5cb00117c80060801a69001c50802a08001b7091adc800c04aa6c0242029720021408018f50024a880ba1c059c000e256dc8000a08052a500600c8032080042da441708012080b2f900044c801e,
  0x90154001003867c00060349c800bc08008bd004450802808000712eec00801e0355a40044080187f042e3c81c094e9e4010e0801eef09012081760d825401ea080038b20f22080c008025d90946208008082e3270009d0804827544000a0080003d08000add16881003205cf84003607b9b000f008024cd04d870807c08004eb0fda28800c0801ef7163d40800e74aa8400041a6b8c005a04c99800380801319004988800c080019908002f901f3610046080031d924c6c800e1ab3a8009605d0a4008235f898007808008c30519a88254170ed0035a24006400f00820467000ddc807846f0fc00160800ce3578dc08018080395b007950807e0367a40066080035509d6f8801408034ff0006a0805201a91c0050622534008a080134f011e78800a08f8fd5000054807a080707900074080120801fa50011d4811e0454e0009201d0fc00781c71640042,
  0x80127d2752ec800e0803379000740805e16620c001e1a0e08001a09841c00100800c5b595644801e08035e70225a8806c081068d003c60801e09615c000201a7a000102cf1000026d293ec000a0802965068fa0801e08005e7003774801a05de50002408004e18a90088058080165500bb9880500807669001fa88070332688006203f11c01d808002f500542480a2535e00003808003fd029b90803c085c155000038803c080220f002d2080460804561000b1c85f03b806400e2080003508001673a08310018026dc0000608005cb1b68dc80360800e4b2a0888800c06ad10006e43e9640048080076d0238cc800c0800565006c04801208000c71e71d88030094c90500002880780800137034fa88018080252704cb388004080042726058080604f1ac000300d8c6000320800de70024bc8010080148d00ee8c803e080143b37172080b2080018d069bdc825a08017ff21d0b8801c32af30000e,
  0x801169003c9c806e0800ae50015a08006043cc4004e080b37d003d28805e080001d09c54c8066124290039611b17c02a008002d703d49480e02f5f34005208001850bee6080020b85213000004801e168020000c06bc180060b533a8005a0887fc00fa19e4200044370468000c0562c0000408008bd24dd8880600838c0300061880120b1024009001fe2400ec08913d3000094800a08017f3002bf8802a8e47840012198bd0001a08040250004ac801217c2d8000c0ccb60003028790000d2085a0c100004c80120803215010568877a29ae0c002e0800161c838688030101628000c0800043036c908098147340003402b878001a01f05400580a27bc00380800377015bb48030080f91d0036bc806c095efc002a08000ad080025f03bca9000a0800335009f3c801e0800025106de8800c080c3010088b0801e080032b00a3bc803c,
  0xbbaf61000004802a0800a970142b88004021210005c036f38001c03d980002a08002d78b8e048062080028d02a908801808db4800304d7e9800b44ae61000ea081ae0300010c807e08001af01c52081a408e9dc1000028823e749e8c004a3e83b8016c9299d001a6059ffc0012080015b067100803ad18a1c019e08037a9000cf080c2080035b0422ec801632ffa000081fcdb0002e080a93700084c8050080835d00770c807c050b44003c5cadbc007408018d9015ee4800a0893bb90000a88012080986f00df4480aa08036f705bcd080fc05c8d804480805c0f002e68803e943dcc00600802e7900d4848004318e3400240800dd55fe67480200800a1309f8e480d23b210800fc0808777009940801eb38aec0034081b569000ccc80062a4b30002a0801a2d002dcc8038089ee3d0000348016080017b0113a0800c01d65800ec806ef0015a,
  0x8014cb0213f4807208013ed0015b08018080063d23d2e080100372c000440801db700600881b60800161080026900fbcd018a1f6bd8000608001f300d2b4808a081228f000138803c0801a9305d5a0800c01cdb800020804c2100bf14800c0f39ac003ca98f2c0042080041b003e3081da02954c023e080009d02f0408048d15a100014083e78000a0800035058e6c8044067cf400106ef184000e2f351000060802c5705ffcc8024080010d08b02480342a84fc01380545940588080491f00353480120800e8f2eadf08060080007f08000c70427b1005608003e50d4fbc801608c268001a080050b0188cc805a0804d410302b080061b2b84000405b3d4002c081fc99000484800c26dca400120801afb001258800602a9340024080274d02bec4804201a1d0013e04b07c000a0802f1108cf4080b0080078d3cd460800408011c30041588018081095700049880440800301036920802a,
  0x80042518399081e00801f5109ed9080140800b6f0152488004080002f7f3b008068080279b024fd0800620bd24001c080016100c00c80080868d55000064801c0802e9d001d04802a0810543003570800e02a14c000a07722000860802b6f0082cc805e01ca28007e0800f59073eb48060081dc5f00027c81041ecc64004608001cf0e9ec8867808005c927e958821608001a5009e6480180800d5500bf4c801a08007cf068d38800658906c003a01ce78001a84251c0060080022d07aecc8016080478301ea68803c08006556e4bd0803808234e3000700805a080006108000e908e425003c08027370007ac8072080696b000e50800602f234002202b86000ce0c9198f000004800c080691700274c80180800107014644807608007550045308026082a1870001548108081466b001714808a080049d0072e0802e0801c4f0044c4803cd462ec008602db800058080398b017d9080140807883000848800a0c482400140800821076994803c,
  0x802e6f00199c8046043740004208009fd013d648012080387100f468813408000590282d0808e080025f03f9fc83e4084d0a70002dc802007a9540054080015b08ddf480820800841027de0822e0975ff9000024816e08014b101ff3880ba01c3140024080093500218480020802335001538801e0347d4002a1891e800182eed780016080577d00047480260876c2100013080240800d810051f880180fa77800a2080a1c30062fc800c97a3a4002a0880eff000148804c0ef970003e07a78c00100800f6b0043d480020e50100018080020b080067900fe2100e40385e80088160cf802c06d1f0800066eb30c003c0b1fdc0006080015100ab988082084e461000354800608030c70027d8802004910800de080694700036481ea0802d49016848813a03b1d4006610000833f75c8803c0811851000460800a080249b031b3c80140801ddb00100480d23587c0000a08003d7078dd4801e,
  0x3ad38000401ae200066080b3090042cc8008080046308004a9005f4500220800b6f004f808042723a8c001801de2c00385a06ac004c0800a8b2c2c7480420800b9b71b740805a4f2d74000c080236b031aac802608025b10007a8800408030910011a08068055cf000060845f4d000224806c0801a7d122c8c80e8033a1400b008009eb08785c800a088428001282020c000e0802ccb00161880640805c4d002e20805c0260f8001c08071950021f080920803ca70034248040080fc9700017480f213434804cc0a1430003c0802ac5000888801a080158303ad148016cfe388004a080e41700010c8004080009701c134801e08142a9002be08002271654013e3074e002ac08006a1088cd8802a0d199c001203a5b0005808031730005a08026084c77b000124802a0800b5d8b04c0808208006cd002a6c805a080008b08000e91a470900020802db5057ee4801c08007550614f4807208168d1000198800e,
  0x2cdab000060fe03400428ddec003aa01ff3c003ca4cc440006231cc8001005755800fc185f70001e09414b10000248024080092b5a2e8c807402f59c011222ee40002001f180000470d6880018080da7b0029e880423a2a2c00c608004d5005b38809c08001d30231008086a8ff1c00128f4a30000408000c108005cb018109002c0301f0008208026ef09d8e4819a080158f005c188046080019104f19480ba0800607017f2881b8023b480198084d1e9000158804c01b00000c0024180001e93006c001e0800125018b28812c093030001808059d1000480803c0800a8100d038800e08059b300185c802a083cf0700066880400800685049c68800e07cfcc0010659ed400323c90c8001802507800100800239055a58800811a088003435277000380857f25000140807c24a12802a208013af087a04852e,
  0x8003f11e8c10803c0810c790032b8809c080080f01e6c081520800e71021c9480b208012af1513c8819a080021d0449e4826201f2c0000e41e964001208007f7014b0080240800c41001ac8802e0800035080032905daed001aca8b68015c08062ad000bb0818a08005c90097ec80c8b538ac003a08000d32b85b8800e1f0c540088043a940036b1f240006c080102100f3188056598a14001093b2d4000e080463d000700802808188c300009081740aca58013e5b9ca400de01df10024c080012502086880ae08000890a284c8008080c42d0031c4800c02c4ec002a0fede000cc0801229013288802408004cdc25340800a08006b95203ec8026089698b00002080600888ef700002080403b45a000e608013370e0534809408020290026348134080e80700059c8222084c9f900020080060800649070ae480465220d800080a6b28003c080002b105b2080fc0802dd305b018803c080064d16a7b080d0,
  0x21d3f80030080006127607880d40807277008210838a056f5c005e08003fd29f3408050037ea0004e8faafc000a0800c610271508176293a64001cb615040012bca4f8001e0800ceb06ee7480a80ed5c400240858b6100009c80140802ac500c7048036081fc49000440802208047dd000d8c800c0330b40072172800002a0800c6d01c85480080800cb33d93f482aa080103f07681880140800af303f3e080300cb140029a2b120c009c080024b0082b480363e8b580004080051b041e2080d2043b54001808005d101fd34801ea094d0000c080049d40f908807208141d900098480060828a470000d8803804cce8003c081b3950000a080be0801ee30acecc807802439c0002080491f004bb082220801c2d163c34809a161d78000637e30c002a080279d000ac88030023358010473049000167eaaf4000201e400001608006bb00393c8072,
  0x3e2b24004e08ed100030080009708001c912d3b10020080002905e5508064374e380024033ba0002a56ccdc00140215840022114660017a02e6a4000c01e57c00e013727c036c10ef1c000a03d69800ea0ecea40024092eac700000c800603174000b60874561000094802830d29c021e08010c1001e38801820d928005adbe5cc002808007e14e10bc802008015410e6bf482fa93b060006008156bb000220800cb7b49800160800233080031d008d0d006c12af5c00366a5b88001e080082718479480e631a9b000d8080c9e30003208174080061f0800955002639002e08028bd00999c801a080052f21f788802e01e564005a814908001e080100301898480540c200400740808edb0002e480404b6fe4003c05aaa40060080d0c10007448036030bb8000643d0dc000c0c408c004208001f301f7408054,
  0x80438b00b0ac801428798c0016091d70002a0823cd700018c80321b119800600800c5b0f6a58805470e1f0002a18eedc00b20802911000798801408000bf02fa10801206f284003a08004455e513880a2069a14000ebf2558002813024801800833d030002288048085a067000078832008b946700002880de08036cd000d9c81b0042d040012051b18017a08c317300001480dc76a1240026b7e3c000282680b00018080015b00abc0804e081da0d0001a4801293a2000006080b14d003d7480260a40f800a001c518002008b9280004080062309f1e0802a0812e6b000564803e082cd3b000110804604a994003c080014b18d104808a080def50065b8800e0800a81021ae48082bace88017c08002f950a620844a080220300070c801c0800611011c4c80aa080039701810080c00800971003580811467c588014a01b9c4004608009050050b88006,
  0x8003f50087f0800c080a27d007938802a19b5c4003c26d47400122f00e8005008191110008688084080110b126d6082c402e1c801661d68d400480862477000084808a080002b173ce8802008003970045b8808408e55f7000020801c2e4c2800420c629400989b53fc02569a73b8004a08005091e49f4800c111194001264f0d8002e53b3140006406bf000240801b4100f348800e080158f000ea480126845d8012a080283f0094d480a801b66c005c210494001608025010f7a408008080014b1948d0802808006170f8160800e080103d13f3c480781cb724005808003df21b49c8198087b04002a0662a0006208006f10f1acc8066632110000c0800029a64428801e21341c00369f53b0005409786804540800c11014a0083202482400018a481500006080048b050f3c8040080250700b6c480540800b890014ac803c,
  0x80023900f7ec80f0ce18c4000c080215b028f2c8012080102b5a4338808c08005bf335c30800a25e51c0042c6f078000e9cb98400be0803aa900888080922e5dac000a0495a8002a4d664c001e9157f8005c08027c5019c00802e0819df3000174800e02aa2800160800f0d003894800e3a834001684d7350029a5ff0ec006008001f7464f9c823e46da00010207e534001457d5ec00820809d3d003db08012265fd4003e0b0c50015a08068b1001d6481620802b4f0006488026080189b0904fc801c080013300ebbc800e063c2800304ce578000c058ea000580800a3100cb708108c55aa00090080010f49614080021a7c14002a0804f91006988803008005ad0172288012173b0c004208020ff0408a080cc05216801860384740066080295d0005f081d4041408008408000b50175c080c00851c00058,
  0x8034550669d0800409f25800260622b40004050754003608042c501e558823008037c903eb28815a02730c00ba17e080003008004550083a084a6079a74001602ee7800d202306400503096ac001808978c0076385ae80002085689300005c801e1abdd800240802c0f010f4080760f4884000c08007c901c50c804e0870cff000060805a05aabc00362a3c00000208ec32300002c800a0800e5d0094f88038080002b0a62e8801e080011901fb94802a080838f000c2880ba1d0cfc034e080cabb00587880100809d6100106880029cf2b4001c0801c4b0483b4809008005cb0049ec80240801237004d1c804a043d80000a1ae7ac0012080335b00955880d85df9d8003215725c004608008332ad038800c9d9d10001e08031c700bbbc805c0b06fc01ec2cfb54025e87d688001c08011450012f0803e0804289003d7c83b8,
  0x8111fd0003c483065fe34000340809787005688803004ff6800560c3964038e0803eff002cd08048060ea0015e08007791433548082080d7d100546080963fb2a40078080006108000c50384b500f008001af00fce4800c08337e10006e480200802e3703ac6c80184996dc000c04ff9c0016080202900850880141c22b0002808020ed0734a0804e08003e501110c80a208002c563dd40801205b6bc00c6d095f0000e082226b0007b4804844c92c027008000ef080015101074501620d84c002289c82f0039c504dd8003c08006d306e5c08004971bc800a24f86540038056d74004605737800780802027054fd8804e080d21f0030e4800607ffe00036094f33500000c800e0a45b0f0000088076080187d00092480080800425297cac802a1fb0f800342c78a0000c08040eb026c88803008070bb003ac8806c08000255284b080180800281005ee0801e312474004a,
  0x9bdf4007e08007e1168f40801e48ace4001832e7b40006d38ef804484130e8004e0802afb046ac482ee0480c001c801bbd0001408001f708003a90095090006889a8c002a3f74a800160803259001854802c080069dc78e8c8006230a08006c080023b03194080240a550dd000008804c0806fd30019e0807208030c70019a4802c080084106cb44806a08578ab00015080380806109000b608010037140002a31f05c000258223800367db30400de08011150de940805a2df88402c804c43400f81504b4023e0827f31000150833210000d323cbdc800608195df0012a0804c080183700f288805a0864ae30000e48024080224b0a8c3c8014a4f0ec001c058b6c0086080103d0138e0803a4d0f94000e0197b0000a0e91fc004a08063f5019e0880040813dc90035a08074080023908003d70099c90052080d4e1000294801408097eb00d78c80280836f2b00021c8008,
  0x8061b500165480245169bc000a34ae380042080078d0032ac803801a0cc009a08000c7117570800802a8c000c6080f805000424803c0802ae3000d3481b008065c5008e0c837c08000596da034806c08020ab00c9e4803808025f9001b5c802a080023b04b0c8801c0823b15000b708038203f20006a15f93c001415a07c001204a980007e081c415000214802e08002654f3878802a0942e4001a0800a1f90f0a080420803067000704801008001914f905c8288080f1a50027fc81da08018eb241ab8800808250370001b8802a30e35c00340801c4f00743480600800167bdfa74808022686400060b22e000ba08002f901cc6480be08000711111b081b67e993c027c0801f67004794800619a6400002080061f1a746480700800d8d003f54803c080024b00b2748038028654001e080067f0d1b288018042878003a0f606c0048082521d0001ec80380716ec0012080a1750001f0805a,
  0x97d6f50000208060082f0230008208052031674009e080001f14884080c0080011504c3c08408080652f01a290829a08442b50002e4819e4151c00010080009d017ca080660a1a24007e080041b0380288018071a78001a15181c00407181f4004e08007793b54e8800c378b4000020802285000bb48018088a57d00009480340803dbb00308480140363940082080044f0146b8801808038cf000408809008001eb02dbe8807208008cb21603c806c0801b91022254800e080164f136b508006047dec000a0800fd13f1470801e6aa61c001e082481b000168810808005950041b8800808038c500083880ba0800c0b37c54c803404697400120800b5d007608821e08065b9000d0c801209f788001002a7f8002408047ed0004b080121e87e40054080010f32d50481be0849df3000038819c02eb3000fc02968801aa081574900336c802a0199b0003008035090032d0806e078f4c0090,
  0x80095f0396f0801a08000c503b18c80e40800e95009d0c802815699c0096029148000637d364001808c2df500005480966b2530002a04ef0c003e03f9400016091d1c003c1ca5ec00bc081ae2700091c807e08008594e56f8800a69555c005408005cb002cdc803c08003470800377014de5006c0800e3b032064801e08008534655a0800e08002d7017384804e080760300dfd880d8082fe97000058801008000439d0a28804e08263b900078c80028f4cc8001212fdb4007050ce7400ea08000a701ec608114572868022e0804b430016ec80480800133080043f03b90504aa083e36f0004f8800e080078d540a1c801ebfe5e0004e103e5c002a0255b0001608004c1027ef48032080031d2028e0801c080003d03f1f8804801a23800121ac904000c0564540054019c14001a1c1cc000103f98a000a40d57580006080023308002b3022ed500120b9b280024,
  0x8006410118fc8030080055101039480c40801c0911bdac8054d3bc0c00c0a95abc00b008dcaef000014805a0fec180064080166f00e3d0808608047dd03f3dc8010080307900f474801419b11c00160801a050a4cd08056030fec00820800a9f002340801a1d53f4000608016bd00c5808076021dd40048176a24001808012b30040a4802608002cf1a729881fe08002a16d5e4486ac080ec7b002d3c80028479300042452bb4000c0eb94c003c080082718eb24800a08027a7005e38802a08001df07752c800c0800107026a9c80142f81fc00dc09d004100000c80080801343050e1c801678f480001a06287c001c064bb400600802db5063ffc80547e864c00841e855c00860414b80012092716900001c800637871800ae7e59fc001008012c1228564804208001cd007cf88054080013708004cd0219c1007a7321fc01d401a03c04d4c8980c0046,
  0x82b98100015c800c084825900003c803c99fffc0014080005307b7b4801c080191b00539480d43bfefc006c45aaa40064661f14000e0802b3f02c000801c13db9800ae0f84540120081b9c100015c83a80ab08a700000c81800806c19002fac80d404f84c000ab426a000260f9dac009610aa0800340a044000380aa9b00078080fad9003f2080820800a8b11a7ec803606beb0000674deac003016adcc003e0800125038518800c0860b3b00007080281eafe00008055550003c0804b07000488810212e4dc00a6080092f04ff0881a46dad0000561269d4001822648c005a0c2f5000a602c2a400202a528400de08028bb004738800a1c6644001e47e968004408024af008d5081c20803c6501c474845488f374002c19a53400060314c0004e080015b00b59c801608281690009d8800e,
  0x8002f93b0f28809c04ba50008c0536d8001220ab740036080d925003ad8801ea67b7c0052080092b84c528800e16d20c003c0804fd9000d9c805e6427080092376bf4000c01c5ac00fa0828dd5000528802c075dd000cc0c693801da08041f300c6948544080002b08001070cf6fd004877bf5c002a080094300e14880080236f8001008136bd0001c88036683d9c00120800acf09d4b8805a08976a900003c802a08085d3000570801a0ba1cc0016080263500177080088c072000040802dd3004188804235313c013a6399e000a80882885000050809403f5b800060800c895796cc80120805c09015d08802a08018d90009cc802414ec2c0002080240b035d88801053fb6800380800065080006b166fb9005a0800d1f00500c802e081d111000ca8802a02c19c001e08b35e500004880ba0801885037af480360831cc90000a8801408008cb0039e080600800e751e20208046,
  0x55e8cc06fc08043b5009d3c804834085c002408000c518309480de0800fbb32521080426b1b8c000c619b1c003c0800161035da48016080281f0840f08006d21e9c001a08003fd39efb0800403c048002a96c33c005a05d2a00002080103f10f15480249acec400662d99e80070080080500a5a880080814fe70025a880be0801979000a8c805a8871d8005a233f34005429094c00241a0acc00a20b460000ec08059db006308828e080063d071eb483dc8d4adc005a0800e2f01e96080129edffc003c084310500005480420800f070cd980801e08003770208a4806808115eb0037fc80165e3b4800666112a4007a1fbbd8000408005ad09fa80803ccb4978008408000531b3f00806e67906c001c09dbb400381cabe40004300000372e0a4c0a4046cfc00121245f800b208070ed00045c805408009a90020f4802a,
  0x80013908001b702553102d808000e90af9a0c01001a1c000860806737004b7480180800cb90e937480461de398005c039340010c025068009e11cc2c00f42b21ec00900822291000eac801a3ec95000121bdd2c00060801855001480803c08034ff04a7f88022103b6c002054c9bc00460801d87084e58805471cc70000e08007bb020f0c804e30374800160a9cbb700000c80b60272000022080364f002b8c803671d390015e5f0fa4006408026dd042c3c80d20421c805c408133bb002520814408007ebc30a98800c0806fbb000600801e080943f000624802401f2fc001408eb58500001480480800f5b009a54801e07aa98000c08066c500229080120c1e5c005202ffb8001a081c2770003d4802a082090f0009a080122ff33c00a836bef40052080050900acf8800c6aeed000620822cc9000dac80d67daa8000f066c7200032,
  0x4416000b40800be97946b8811099e42804080823ccf000188800408002b334d70080d40800b15002b48803c081ad130000a0818ac91b3c0044080161520d2fc80d8121bec00460227580074080134500b0208040a061a0001e0801f910008c4801a0a75f000282bf0e0002c08024bb001f48804602accc003616671000d24ba47c00569b1640002e081a94500051c800e082b28b0000e8802208026270098dc804e080f583006018811a089dbd700006c812e0ed7e8018403b490049ac7e124004808004bd0390f4805810bd1400260728b0002e08002a505dccc80360822ab70005b8802006a4780054080147102ba608036092a1400340800d3d0977348030080083f213abc800c08000431426d4803e08133810006f8801c03e3a00002080463d00313c807e046660001608007b503708c804e081342900088881500800f290362e8807e081ce9d0001a48276,
  0x6f5b8026008001df01eff880400805399000498816408004270a3cc08006080226702ad24804c0815dff000c6c80260801da5007af080360daaec001608003fd080044300e4a9005a08003050174cc802c080030102ed8c801e4979900010080af090029108054093b9ad00001880420803277001ddc80440800e35006e84811e080055705d960801a2c8ff400dc02b434008004567c01380c92ec02c40800c8318c7048016073710000604bce4003608005c9466e188096da7bac000608542e10001e080d202d3fc01a60800347009df0805a05353c0012082a6d10000c8801e161804003c080b4650036748004080010d023ebc8024359544004827bdcc00480786fc001408af9e5000044817208001151b94f8801808bab11000048801e0801d8903fa2c80060927f0001a080eb6300319c8034080080f02856c805a080a76f000ae0802608001eb041f8c807c082f743000054801a0800aab5454e88064,
  0x100005387e9b0803a080152b01230c8048080246700759c80600800089027aec83b6082a1fd000a00800408bb8bf00004880aa080025900b984810294b3e001920be09e7000004807608083dd0033f0801e080118101620c800608026c900f31880980800f470034a88180061978003008003b304ab18806a080c1490002ac805a3814b0004840d760000c0814ced003798803c08005cf03f990800c089e1eb000018801e0800e8f003144803614a7500032080019900c734801601c5c0000e04a38c008a08002cf006e3080303cc53005280804c2d0185608028080860f00087080120811bdf00126c802456f28c00240800e1d0092f48036082e2dd000090806c6a4e9800080608d800160800b6508ac6c80020800b290137d8802e081236500137481d605e330000a0bf4b4007a0820a890000b8802e44b9ec000e18d130002a080098500baac80a006a2cc008687a33000180803dcf00250083dc,
  0x26ac801420800925015c84804e01bdf801040801a23001ca080460999b400d40801a3f002f4480120824f530001a881060800f1706930c806c0a3134002c01b7fc006a1eb0e800360726e40020100002f1e4b74809c08006f100a564802a086480001c08000df1af1a8805c08044590003b0812c080387d0626a88034080fe4d0005d082a80809af7009980824c08001b7016e08801602649c00060800eed10c2f080364fc08c007e080b4f700061880320800125017b2480280800c83006edc8066080030100e5088044080006dd28d4080a870bdd0005401ec88003a86e58400800c5275f00000482dc0247fc0034067dc4001a0693800096084c09d00011c80400a07dc002a01e4800026080011549a2ac8082228e7000fc080007f02872880180800c4100829880180800dfd006168800608019970065ac8060080183501e00c801807d55c001e08008f9006a208038,
  0x454e8002a64de4c00b46f32ec0198080166f0b0aa4801c0800e270266ac807e0559f8004275ceac000c08094010008f48006080024b08003df011ac10066464664006c082d56b000204804a50e208000a0800d0f1817f4824e088b2eb0000688178153798002a080246b0012fc804e01ea08000e0800301080046300faad004eac4a40000a080019998b67480120372d8003208042f1000cd48028082b70900018c802c107f2400de0d90c000100800059080018d1c16a100d401ef0801d403a57000b21639bc00960b0ac00060066180001408008bd002d688072214c64002408149590004ac802e080033500c21080cc2752f8002c0801a030034608004082decb000a68809867c14800dc08004fd01929081200800abd0115b082be080014b032de480182fdf9c000206c20000362792ec0060080236b00ebb4804808015cd318584800c7fee440072,
  0x2f66dc00480bc5ec0036080a3490019688020080044900999880764403340072053388006c08006a362c91080140203c800040803d3300486080500336400058080013732c7f08008080001f10bf80807c0b1d380056394f0400c60e2d3001c2080115f000e5c800a0e39880066080021d0800301014605003231ffd8001e08055d900e86c8096080076d019960801c0802ce1094ff88084080009d029220800c08005e71f873880260920847000014807608077410186308024080022398dfd880ce06101c00460c2a600008088dbd1000070800a0255b4004a080b5990002d8801203d7fc0106020478020408018130011708158080023301868080c40a3b48003c08dd80000608039e501ac948074080016108001911426fd001801ef74002e08003a900870080200804ad500a840805808000ad34c83080b40800ce302a378801408007bb0971808180080623b0009808234029a880048,
  0x2b2d8000e0800a215a5d8c803623eff000480e6a2000280c8430005608083350001f482140803cf102160c815208000c1061c88802a14884c00060a1189b000008800c086ba0001622e7bc001a083e33f000040806a0800a3d006a44800e025090015608000ad08000ef038af5035a6561b000ba4347a4006484c17400121d8c50002a080202d02d4a480ba120138000c080003504d19080080808e790092e0800435242800728f10cc000e033a88001e084536d0000448046080014b3fa23080080804de10008c0806608342850001648028228cfc0048080052901553480684be55403ea3898700016022a040012194e20000e08323bf000074802808008c301583480541e3a2c0036051c600048080008b25aaf0c012081ce4003004679400660800017382140808444c0b8000e080524b022dfc825e1ac5600076,
  0x96d254000e0800f07001820800c0805a3b005588808a08008cb1c6514803a1faf400050080040f009e20805a080082900ad0c804e08084f10038b080a208005f300346c8034028a04029608037610041988046097d31700000c801a0823ced0000c88070083560500004880b648a334005402845c0016080612d0182b88018021d38003241fd4c006c0808b090013848046088bc2d000120800808002330091f080460800ffb09e64c802a1a0070004838dde0009608001a3469e54804a0a972000d60822717000144807a038ec001f208150b50004b4802e32c400000cba4c0800020800287cf6f04801608001af009dc88006080253102439c8116080064799d780808208001df01ef6c80e0080030507e14c8436080011530237080a265f94c000c0802ea3084cfc80069a8eb800d208080410095c480184e32940054080a5970008dc801a08259ff0001588004029a30008c4135180010,
  0x8000ef060b4480c608005d10077e080b4080008b10c67880f00802443004018801008016c3005ef8808001db18002a08014a10077b480b208055a900fc0080060eb644002408001f300b574806c0fc174008008019b5005adc80160e380800320802333018544803a0812173000a508026c0770c02e0cf56dc00060800cc70052f8803e0806d2500056c806a2091d8002a0239c404b20b9d50009c0800161262ee88048080041b3660288034080022d0800251020e81004869baf000240e1f7800140a1180001c08001f30114a880b4ac57e0002023906000820810f1900029480180800ffd0012b4805608000614e41c080160810d9b00018c8050493b4c00580812e4100369c80620800329009e8080163d0c5c0018030fe40036082218d00091880f6ac071c0038080250100139c8090565cc400880800ddb01827c810808008bd051f2480aa0841dad00014881c06f796801e6,
  0x1cb180014081367900080080a00800dcd002340816208003cb015f6c80960268b00104880a98001c0800dfd02e1d0801e081f5af0000b4809e0e3518000a0b6d8403ded8d878001a9425740072082e0cd00029080a2080230b0073dc80720833a0d000058824c0d04b0001008001070c98d080480800859501cc080089d46f0006a180bc4001a21c48800460800133043134828e283800002408000a70800185018859003e082ccd500007c8006080136901c630800c080a2950029188028080007f08002bd03d51900440bf44000643f391801400802dc5064d18825c08020ff00444080660207e40050080040727a6c48006172e88001208003fd00377c80844d5bac017e1b312000ba0800b472d4584802a08000e308001cf109849002c1bae8000120869b8900010c80a80800d870010cc800408020e302163c80300936a8d00000c8066ba055800e00803b1104a54882ca08165470018bc806c,
  0x8007ed0e10e88048022e980018080490d000968801e08a16e10000bc8060080037759bb7c806402097c00200802417001b8c8078080033d36ca94802a08000ef04ef8080060801f9100cea480ac0803167001e9c80500800dab1e561480dc44a9b401744c650c03aa190cb8002a08487450000d480065ae038008a06565c000401ef0c0026047a4000340805261014418802606412c000a0fa938000808017c90c1ee8800a0800305027ffc80323e9f500010019dd000aaa4acd40010b7ba24000e08002e3013640802208001511be334806e9f6a600168d06bb0011e24692400e60216f801a40dad800060080029301b9408048020f9000100815c1f0001b080685ca64000640801697008538800608011d1000d2c803c08bc5c0066061008020a08006fb0023ac80aa0f07c0001c08005f31b76c88020080bf710006988010,
  0x810c800a009b445d0000188008080a4c3008228805208001e74f49dc801e2cf4a8005a080ae130002dc80207932640040084b26f000204800e03597800420f27dc01c608a0caf00001882460800cc700492c800e08001610383f0800608000710a39b48004080013d0c6b1c802c080ecdd0005fc80a60808d5f004b48805c08008e9010b80805e08032630008dc818608004c108008f5003d3902a6080ca250046a4802608016b5001ea0801c0248b8001e10527c00360e2bc0001408003fb745f788030080451100d868801c08045bb00048080f0080f7a5002220802c053e18004808020290007888024082438f000370804808013810b1e60800c080892700164880ae0d9844032e1cb450008a080044300459c803208041cb05697880160825eeb00069c80200800a750bcc2480302a72d400100802eb700117c805c5ba39c00780801de119ae24808208000a70800233018601002608000c70d65dc801601dbc8002c0802975017b708054,
  0x80005303c43881e803ab68009008000e30390e8802e093dc63000024818c047cc4009608024d90024a880301cafb800560cca540048080e837001fcc8012081609f0000e8800a04b7740020207bb400a808010870034248006077ca8001e080214100ce148060080679100440c80121848f800248a04f0000408186290003188048080b8cd005b68800c0806a91007c20838a0827e23000ad483560801f7b0bd620801c0af578002c2b2710000408000e924f7f8800e06988c00460801e6d000ba0802489164800a431ef1000f00802d3b0293f08064080366b004a2880441122e0003c08000f108002dd0793d9000a126eac002a08009852e8a808044080a8e5000b188004505ad000740802485120b388054080020901b5e0807c08211370002e880b408046f9039c00823c0f8ae8003a08a33c006608021850071e8802c080325900c8b081000d575000f8081ec3b00020080cc,
  0x801feb0065908120bda870013207ecdc00540490cc00e80a9ac4004a027d60000a080dd3900117c8012080a9a300b2c88096022d040014057d84004c080c91700068480424a5fc80050080346902990880ba191fcc00e408054b3001ccc82c851e514019e0801b91001050804207038c002608612530000808010490560008c08082d500045880b20805f65000d7480e40800043096294817603dd3000062ba9e40004080165500e10c80261bc55000b408004e100ef48818617ad0c00460270f0001a08098dd0001dc80288a15b40032080a4c50001e881300867c07000228809e080011b080017b00f80d0034080420701ff74800208007eb03ede080240802d1d002dc881020885dfb00005c811a0802fb300686081ea1a56bc00360800241ca146080680806caf000b3080220801f1b04254c80120800b8d0206e8804e084cacb000054801830cccc0066080081555e450818c,
  0x4782000ba08558ad00003c826608004cf3d0c60828e0803c8500286c80be069d38000209c694000a38a27000020c12c4300000480a604caa0000c080046903937880ae084005d0003b48006080002fb0aea0801e06ccb4007a08108950004f080580800047041a00808a082b6f900045c8078080089b0021b480180803d9d061cbc80080edf940084080da0b0010c480100800b89a3197c8140080944500064c8040082b9bd000b64803c0800335076e24801a031378004c4035f0002408000b308003a108a9a9004403d4800018185b300012b6989c0016084d11d000300801e090743d00002480de0800a99002898801e0843b190001d480d808000fb400254802a080f971001a8880060807faf00171c80ae08012df0077a0814608006b9021a3c83c455f68c008c080020b0ec67480ca080124107bae0807e08004a308005c9005ab5004e08001c9080064d010cc9001408006830dd5a08010080017b87c2408006028cbc000208000830256f08030,
  0x850aac0018080102b00174c80800800985005194811454e75c016e08000ad09ad2082ac35bef8002808003d70fd4b88002082315f0001f48066030ec800280898680006080001f08005270973d5005474021400121000025159b4082a07ac70000e683c30c000a080157d0150608006bd1914000c081708d0000b480020800923001918802a46eff4004603baa801b8084f645000068810e0800e35001f64803a08053db00094882a8080174100e558805a080066500304c8012943c70003008011ab037fd08028072cc000780419700018080003b159ae081f40e4968002e188f34003e0800e9b101620800a0804ecd000384801225eac8008c88a650033a08018f500a554800e0811cf50006808004084396f000108801e0801fbb00255c80803b2324000a2b74d8003c080553900069080200785300030080059f002cb0801808192370002208042493504005e,
  0x42f4680168080545502c1d880aa01eb7400769cfc78003202735c002a08909c10000208006098ad6300001480a0084f28f00012c805437cc5c00ec0908bc02be849b6800420d8044002e0800a9374e6c880c60f64d4001a08221d10000688010bfc988000e6efd9400780800b0300922480a00801f7507d7548014bbdabc003401acac0012081d1bb000c48802c54cbc000060803e3300973c802408000fb015fd4801e162e5000060804c790065cc807c080a1b700717c827008000bf0202bc80840805567000654819208000e3011e208002080015b00d54c80400801b4715a4c48068023edc001c0801ad500a17c80b4109adc00bc0311540034080f067000294801e08002a106a95080620386cc0252262b38005a08000c50a63b481ce0806811003268801e06d55c000a0800e5900463880381487780052080010d0619d48024080025f0074c4800c,
  0x89af7500008c8012080de0b000ec8800644c69c000aba391800264397cc000a08096cb009978800c11172000140590a800281091580054637bc0005a0800469005874802a028488001832d678012078bb38005c080819d000c5080761442c4006c01dc7c007a0801421000c88800a08116ab0007ec80080294dc001c080187100093c807a0d07c800cc0815aab00169080dc0800ce303481880ec0821c01000be080ea0e2a8c022c0800a1305303480bc757d8c00d60205b00164080511701b658800c29f5900046093fe4001217aa80003608003f501edec806e0869b1b000088806a0801b2300fb1c80b40800f6b00113480c2080067f05243880d8083336700009881ae08070bb0013bc80602bb804000608000250dc6e080363e23a4006c2d7c2c007e0446a000560a9f94001208033eb0116f0802a080d2fd00271c81ea,
  0x80485903b9ac802c4b8c2c004e0800e570db8c8808a200b3400f002a1fc0120035dc400040a395c001408135c00101926e4004a080392f000970806c23e17800b808006f705251880d2080008308001df2ece25006e08093e5009ab88028037ab800120801163007914800c0a7b46700000c804e9f6cc0008a130fec003e0962d19000010802e083651d00005480541d07b400ec0335ec06120cf970003c0801b47018f28801608d4ec009cbbde7400020807589000cb0804c0e47380038078bd80022092d3c0038082723f0000bc80d008019fd000bac80028484d0003c31c6e80010080017500f16880ae02f61c004e082e1a1000060806008000fb03cea080c208025f7009d9c807e027fa0000408003d1b7fe28806c0812739001a4080360801105006bac808652985802dc080041b74441085dc0df7c80016080493d0020048008,
  0x807d45002044803a085eddd0001b080247ed7280008ba43a800b408000e9033dd08016080218500c89480240e40fc0086314e70002205361c003e9ff650009a69372c001e75a500008a027ef400200802527000914807e080124101e7d0801e07817c00280800d87037adc87b6088cd130000a8817a08014bd009b3480140800a1f00227c800a08023630af7e8801252740c003e082147f001238801c021cf0002c0657580030282988002ad3982c000a08001910781b0804a164aac0016081b20f000690800c08072d9000fa88006d3b1bc0036080041b01a640801a08015370181c4806002ee940054784d3c000452500c001a038038002ad62e3c005404528c009c0b57d400541c720c0012082e2c700023881ae080018500f1bc83e015ce2c0036080247903f26080220800d1302325c8002080a1c3009f98802e,
  0x80560f00c2348020080a5e300706480b228da3000bad7ba1c0344aec4840102080962f003350801603fd14001808006117150a480323e041000100801da509063080f0073bf00308b7bb00004e07b68c0022c2a4e0000608001df0d6f8c804a024580004e7d3354009008012bf0a30b480280863f05000084803c97fbb4001abd8c38000408141110015c080065ed4cc003c080051700d6ec80ae081f9e5000c60800604aa24002c60bad4004c168bf400263c7e98000c080002b0800649054381000a0813751003f0c80122d1038003e2d02bc004608014cb00c6c0801808006ad020970802c080015108002ef035cd9005a081362700221c805e02236801c808002b30083e883863f2c6c0418080326f0023ac801a147988003a255984003208a1900006081710d0013b48048270574002201f9b00054082a3010006a88002,
  0x9714000840806947000948811606ffec01e6080f1af0004c080520806e29007ddc8012872cb80014093357d000010802a08000e908001010111ad00940824cc1000444800250771000d006c330002c0a66279000008801640b5c4003806700c0004080305900063c800639f37800780805a2f00034880bc0800883021ec081ba08006b902952c813e08003f10f90308192297ad40026080153d001e20800403d2180038084b71b000178800a08021e90136748038080024b19948c815a08071d1001b30849a0560ec0084020d640018080051bbfd70c80120807d590010608042031dd4000c0d39b4005e0960d800180800a7f036a9880240893d00012406bfc004208077a7006d98806833534801d40ca490017408018b9005878805808017b92116c88068080195100b848802805c538001808000490478f8800604fd34005608000bf0b171080160808785001a348078,
  0x800cb305559c8066080008b0ebae880182b2d68000c08011d11e9ab08032080310900328c8016089c2b70000c0804e0801c09084954802a05bf50012c593ec8001208008c320da1480ae01cf08002c08000c5607b20811e080017b00aecc81bc02f70c0014080c37f000304802e08005810409f880560804bf100247c800c8f67c400a608007618d4bd8802c080043f137380801608001e7008ff4803c0801813147fb480720804d8d003618802a18b94c00320800713025e4080be08451ed0000b48008bedc0c009028afa400480bc5f9f000004817a3f989000c4282d38013a0826240094080069d00972c8048080048b7082ac806e03f08000343c3168000630ea6c00961586a0002c04656800300850e5500024881d40a4d800184081485b000108823c08000890fe6008004080015100b1d88068080057707b17880161fffa40084080071303752480260806380034,
  0x8091ed001734801e264030004a0800b51021f8c801808008bf003b148088082f29d000084838c080020b00ed74803a080006505ea10801e9e6e5c02640800611061c2c81e6080028100774080061b2f04007805badc00745cbc640030080258d072b2c800c080e6cb003764800c0f414400420803865005b78802a5dde14001e080096b056338803008148d50014a8809a037044004e0aa028006e080521f002bac801e0800b9904d3f08028080594b001fe0800c0800a1f0028f8803c0800239010a70809808005db76a8a0808208006d303b8148062311a6800fc020960006a08000e508000e907bda5000e28099000548ec2e80180614218018663a48c00600805d4700488c80a20815df7000cf88030082bb4d00068881c208010a30c8494804628d0280018080050316e0a8802a0803463003dd48006080f6cb000168807a08011d70041e4801608003d736a488808a88d364004e02203800a2,
  0x40707c0026081fadd000080804822d35000a808048590003a080fc0800c9d0088188016080b875000144805a0800557004ba8805c7d155000280808551007140801807e69000480800c5f007800800205425c003a043c3800440803c4f058900808e08021c701aa548062080038b00fca0805e01b20400080814db50000dc803c0ba734002a0800a7f1ff9d881540800083098fa0829a01aab4045608001070f5d00821e325b04000408000e5065484804e0a8ea0002609f151f00001480300804645001cf4804004551c001a0dc7c0000c0800869006ce88018ae33f80024080dd87000410802a0804423000484801c08001a500bf04805408051d3033ef4803c0801ac90660548050c8362c004e080775900b7f8802ad088bc00120803a870464f080603a49b000480812f3100398080e8080189d04acd08012395bd4008c080006b0aafb4800408021e5003a2c803008028bd00f57c8030,
  0x2ea0880090073e48002a0801e2f0031748014920b6c003412ffb40030080058f05feec804a08139f100025080642d3ca8006c0805d0b00d5f0816a0807b1700095c8148080050b00e994806e90f7f0002ed31f7c011c0897d0900002c81380381dc030070bac40016080013d0939c080ce081a42b0016e48046691c98004a080025903aa448082080d459007c8080b009ef200016080143b06e37c800608092d7008388803201d504007ebcaa88008a0818aff000e0c80827b22500006d85664001a59b6d0001c0800bb7017ce8808a0807dbf011a6c801208010c90ab0c0801806c450008c0800239011db881de080b1730012fc807a08003f5026608817808938800f20800047080060703f1c5000401dc3400a8080a2c50004bc804e1ec3000098080909500f5908028042d8000560cc85400d808038470044e481c608013692fca48803c080028d013320802a,
  0x3c4d500004080020b00766880605e5b8800b00804789028a78801e0c0bd40064031c2c004809595db00000c8014080098f0023bc801c0800f4d26ce74803ed33cd8024c08171e50000a080403b4f6000420848dc000c587934001a0811173000830804602958c02c602f458036c1a0f2000b208000a708000ef337fed004e080003d08000f10b41e10002038794006601e4f000100841e430000f0802608013670063a4807008001c9007e54801207aa60009808007cd2b2410800402ba88000606fc84003608012cd012a50801208018e500098480660800a7f01278080560805e7500913c801c08000d30481bc801802c37c001204c06800f80d8058000408002a5046fb0805009b6d01000010800a0801343005cf4806e0808f650020c080340389e801c81236a803f24536ac00340804c930309b48014080594d000b8480780813c21000ee4807e0506f80010,
  0x8012b507869080b6080eccf00025c836402385c008608035b7002a10801808029e90200c0800c0800269075f58800c01dad0000a0fcc3c002a086370300019883b6296d2c01082af1b4000c080004708000b503a7b5002a08003a100b0c08058080156b0103b0801e1040dc0026090c98000a053814009008007eb00ddc4800c98742c006c0800251016a4c81140800aab00941481ee212de000ba151e14004c0802975002d24802408018b3007b0c803c52e84c003e08002570bf93880460805897002a3c80320837793000418801e14969c005a02a66800280800b933146288056759c64001e08019cf069e0080880953ab7000030800e08c77400cc085294003002aa1c000a080c17900160880a20a40ac0198080063d1199dc8108080023921cda4831a084fae10002b080f6080059f040dec81bc6674e4003c11718400fac9c240000c8491f8002c,
  0x64f5c0007408008ad00e87884d808013c30178f8800204cbbc00041f947c00c608008bf002f708026121d6c00660800ab5020038800a02055c002002820400406796bc004801b24c001e08030fb06664880ae3aaab400a40811167000274801632a43800260d4174002e04d9a0005a070adc008a08007c90073f881b008007ed007488801a080010f039cc4802a10de90002a0d722404480803c97001824800c069d8c006c08a624009802598400060800a93075020800412a758007e080933d00041480ae06084001c80800b890588f0805008019450c2ed0807e201b2c003c35653c003008022db0018f4804c0800493003144804208004fd00fea080140b27f80004080fa07000390802001a1d0005206c60c005a080cd81004e7880260ce11c001204adc800840803235000aa0801cb965c800fc,
  0x27d9800303ac758003e080a80500088c8156080289705d490805a0854bbf0000d480120809ef5000418804e09f1b40030080471701883c803c0808be100969481420800017a31100813e08042e30024248006080102100af088008dc1728002a9ef7040030080169f00214480940801247005eec80260800b0313e7408048089f8cf000050801e0806c9100134c812a08019ab00f1208090421e00015008003f504e420817608016cf02392c801208003130be2d084800801a2d0bf0508042084047d0000c4802a08316a3000118801ec2077c000405e89c005a217680002c0803e57018758804c080059f051030801a080074f01d0ec801813d9e4005e0806f0d00efd080240803d9d055038806828e518000a09519c00ba02e170004a0876c07000134801042387c00320e8708000a0ed72c0036698b9800180f8988003e087108700014c80780800d210142548076080112d0059d08078,
  0x807a2d0002248034080157d00192c80264cfb880006080107902d044800c080049d072b8c80780800ce301852480403da40c001a080135d0137e0809a08003a103327c82ac51cd4402760801d7d0013088072377fac003c0800ad9c62ff4808c08572c00120807aa5006130800408069b30005e88026080217d07c6cc801e10d0000016080371b03aa64801a1910e0000c4585d80016436dc400380cf38c00180801e2b03b584814a0802615000d5882da08014d501224c80da1cd9c0001c080040f02cad880500393c8001ccd1250002408028070b8db88102080229d0018848026081555700273880a805e4c8000c12d310001e0800557b6623c803608001678fdf288100086ff49000078804818835800846fdb30004a02d0f40048080c047001ff4812407280403981d3bdc004c08079d9000b348002080041900953880580801999000eb8800e42a10c000a,
  0x8013bb27e7bc805408015f701268c80960ba118016e062d440010080555100039c801208163750001988044080f773000aa08058086ac1f000030805c11ea18008401c01004d8153f00001ace461c0006089f3e500004080220abf3c00480802f290909848072080067f7f462881620b2d3400840800e570088a48026080ee7300083080420cda68b000004803a3ebc08000616c3ec00727697e800b60bb7b400ee0356400008092db000580808d23011700803c05713800aa0803f9102778480240f5ee400420805ed9000758803c085f9ff000050862a0d903c0082073998001408001af080025101abf14054069cb8001c08000ad046d70801e03daf4002a160b0000240329b8005c0488000046083158f0007bc802a0800e95003f608032080164f01333c812a08027b3008fe880d2083378700047480780807ded009e34802a0238800032,
  0x1e1bc000805fb0400480800269259bf4802813a45400440dd6e401480806d2b0066cc8264080156502916c80a208018d7018300802608033a300df0c80c610d5b8002a08021730c82e4809a082a187000c6080140802c2f06d4d88006080c01300a6f480040806fbf004f4480c80801b3703df6c807616fbd8013e0569dc035cc0d67c00160391380024080008b1497c0804291a03400440805615004ff4804897c0f4001215328000d208553ab000184801629eef00074be5f28001e36ccac00ac081f0f30001d4819a0800745126e00800c025b2802340801021007e80814e0800655017c4c8012080002b05f640801e081c6c70000b4802a08025f90010b0806c0804e3d019cf8803cd697a0000808003d1006c10801e02d12400480c704c01da080201b000e90809408021e51221d88014810d00001e01f394003a02e77000b450a1680026,
  0xd21778011214ca9c000608000e9019278802a08001916a3434802008000c708001cf0817ad0066061e28006450b350000828dbc0002e03d65c00240fd98c01524de3b8003a0802f57021da4873a037ff0001c01b408002a08010b10b57348008080025700ca4c8004080788b000e6480f2047eb8000a080b58d004b9c802c080da0900050c8052146ec800120ce634002a08079690043808014100001d08000495337e900160804a1d00afd4800608001f70179a08072080062f096cb4800c080142f00438c804a0801f9709e0f0803404e318002c081e4eb000310806408105f50003d88026080082100842c8070c0fe34001206a03800083b79c80046671cf400d208007574302d880125479bc001e080071f01d6588056080715d012bd480d2619a98022008005cf11f77882ca0801ec5025dac80980c5da4001e01fb98000408002d708002f5023581002a2e5a2c000c,
  0x80060700af40800a0800c7704887c8056082280005e0800c5b09e10c807e081e51700007880180803e63003f7880600403f8004e782a9c0284080020908003d101bbb505ec0a04640066289290002a0815a5700294c803c2964fc00325187a0006008f7ab3000020800c0edd28000c08002a50055308046080013d00dd34809c080023900b76c800c08002690bdaec805a080112704c860800c080010708001c103e6b9000808272e10004888018080052f6df0e8805808013450849d88008080017508003b300d40900526543240020085625500014c803c080ede300023c809608080ff0088c080587c1f100156080018505c1e482cc0d05d402462a964000e40823cfb00020880c6a11f7400700801fe70090248036040e6000121f9a4c004216b3d800902b00c800080eb5c8006608061870024c4805a04b8a8003a085f50d0000b48008d72d44000a080136703b61080b005c0b00054,
  0x85d810002a0aebcc00520803497001308805608012af017e948018303db4006408005d506e25c802c0cadaf9000004806608006170031108046080011908003a9015e65008c0f2c9c00464f4ca000860801567001864801202ffb0007637b9b40018080013d01a6ac806e0831f0d000158800a01d97c008002bcac00be0801709033e58800609c594006e0800df30142008042080430f015adc8096080bb910026308006149704008401a2f400940803aeb049b2480020800e71028630806418397805b41197e0020a4637fc012608001cf00c68080043d4a48003c0495000026d629dc004608049d30016f880140800029082a00c052080009503068480060800755011a908048080089f0030c08054091ac2b0000188054314730003208ce36300005c80241ae7740082abda400026b42a74000a080187101632080ba0800a638d4cd4803c0800cb3001f44801a,
  0x16b6fc01220812e69003c3880fa081c3af000ad4803608019fd000ee8801e080187d107cac806e080134300919080820802cb705c9c4805008b4b1b00005c8078080179b004e748034082af430000b4800e080043f0728c880043e61f00018080075701d8e0805008160a9000100801c080092500769880081720a80024080673f0034f080420800f7f0221b48030080047f75cbec831867b614023408027a70041bc81480e244c0174080599f002514802608062e9014b10807e179944000408113db00024c801201ebb8004805f598008c08016550088a0802e08ff881000024802a080990d000c3080c60835b6900011480ae080042d04fc98803e26f8b400901b04c40048097a540070129f84018604eab0000208fb737000044803603074000062a745400120813a17002770801008003cba8bfd080060801ca300b46c80260801da7000b98800c0d4c80005a08125f5003644804043a43c05de,
  0x58d40400400805d4701b0b4800c0647ac0024080010d01287c8012082bfa900015080180435c0005a1db5fc011608000a708001e70a7121004808005ab017030800a03d134000803406c0082080921500d27880300800c613b7be880360801d6905f61c838a080480b004758820c081484f001870807e080191501117480280800d8d13157480020290e000040802195000fd88014081212b0013f0807e0209cc0190080048b0070bc80080495ec005288e1e0004808010b10b535080501d9170007e026bcc0046080011b08002a10535f901d607702c002402ff5c00588b953c0008035624003a080033d005700801408016f9023d3880e802b1880120083ce4d00013882120800bfb02429c800c080289f05a2e4805e080008b0adeb0809c084c6b1000348802c0b2cc0006008071f50057808004335d18004408748b10000b0800a7be424004e08011590218408066080040f15de6c8264,
  0x8031450036e4803805d404001008007c3c132fc800e0801433000f2080280801069035370801808a079f000060808408001a3016968800c0800fd15484c0835a10ae8c042c2d7a4c00320807ba9000290807010815000320aab7c00221d8ea80036a84a340092080264b00d5c880640214b000f808002ef72d100802a29725c000601a0e0002204a01c00e0080035f05cf3c80360801f9d027cb0801e21dcc4001c080009d02f97c800e33b1e0003c02a0980012080170f0054348024080006b08002a104d675002e106b60006e04832c014e080153d0055f8800e08005fb10ce7c808e0832ecf000090800e08024cb004afc800c081ec4700008c836008144ad0001948330b5bf9400040802659000dec802408019b107f65c800c0801933004194802017a52400129bbf3000280800c251350c08096af3fbc008a0800d3f518100800808006bb336f50816e08b649d0000748090,
  0x80e63f0002d880120800b510de9ec800a080184d0992708030273b70006e72c7fc001c06c99c006818ac24009c08006ad03e2e480780804c7f000cc480cc084505900036482b0080022d29f694811c73e3ec005e08013bb009c48802c03ece0000c080062f9ce818809035df3800ca10d22c000e08087f70005d8805408070c700f430801e080c22100163480d61ca56800382af5d801301ac7d8007a01f1140006080026b043e6880160800ae701e594802647e8200022080eb6f0014f48090080083f00408c8042080061f543258800608000d32d7404813ec3f270003808ef40008801ea50026008044530097f0824008040b700083082d40802f4b003bb881880809a130007a8802a0802e9d030b148006056fc800340800ac1001d10800e0800529007dcc80240d235c001c0800035080051b04d3f500500994540004080089b01b2348084428b7400600803e6501d6dc806c,
  0x803eff001ee880160a8804000e037f400006090fec004051546c00e6280b08004c4cf9500012080b2c300020480ea0800e75004668802ab8ee4c00aa08004554fa53080100800241122eb0803208006fd2c4b74803426169c00060800083080009583ef0900484be8f8003eb7acc4002e01f4100006081912d001a64805a13fb90003c080bcab00adb8806008001d3016c3882b40803d1b00115081000802c410219908504080163d000ee88008080492b000e38800c0800f6b0022408028669cf000320802d430007f4806c3f866c000a3aec60003c080006d080010704bac900182a6df800680ac918500000880040215a0002008002a1017620800a080253d03fdbc804208000ef776028800205612c0030080185500157c806c081104100037c811e0800e870a6e3083a206860400066fcc00002c0801e3d001aa8800608006a3028d0c8046d9d730005c0805dfd00a0a88048,
  0x800e5d0242c0808408043f9001588800c08127fd0003e0806caaf5d8007620af6c00980802dc500e3b480ee0800185080028704c77100ea0800083080077902b0a5011c08bb35d00002c803608167d70003b8800c22cb40003c1cdfd8000a0ae3b400240e793c00540bb5fc004e08aa7b50000a8800c080e6cb0020108320055d50028e02969c0016080004704f308805c0867d650000b0806a8a255c000e08000e91ec5208012041f3c000a080060d022c68800821b968005a08030d7001c248040cd0d1c005a080083f0342f0c096b4e8ec00026b7b8000460891fa90000cc802408021af020f1c800c7947fc006c0810957001a7c81ce08006fd03fea080f80816957002170800c080dcd5001bc88006080bcff001cf4800a1046e8001e01ee94026608018df00d3308330080066525d9f0827c0800599c6f57880400a1178004a01cc540046044cb8001216bb4c0026,
  0x803481000720815c285ca800ae4e1a04000808be1dd00001c800a29abb800060624fc0002066148000c08b5355000040800c08001cf8dd378803a02ef44001a331e800054080042d25e3988096080607900184483f02864b400e40800829033cf4801e0805a6702e95880640800607002700805a080541102640c803208075770022488018080112d1067c8801e08018a705381c8052080045d716d18803c080180700846080060922d4005c042364006a029208002a02ecd4004a06ca60001010644000620d2b2400d8a1c77c0046080074f0c80408074043328003c0807d6300032080de03b6a40016080051572ec8880080800c0b0045288052080015107181480a803ff54003c1e171c00500801d95001594811803164401c40e7f5c0178426f6c00aa0809ac70037a081ba02ab7c007e08000c708001e703c7510054080003dc1beb88044,
  0xd85f40032080086905dca0805208000ef017c1c808a0800d2b0034f880f20800a3d14c18c811a01d9f00064517578000e083bee500025c807808068c5018f2c81ec11d6f401da0274100010080001708008a509de91002a03021c00120800bfb2205d8802c0d18c0000a022b24007e085cbc90000f0804419a6a800dc0800293022ef0805a02f754000e05ada000600dc3a002c8080009d08004550330910156080050902262c806c03b2a4003e08fe4670000108006080ae0500034480400801d890058a480960800f170103088066a3356c0092a5ad980012080725500267480286bee6c00e60ab7a800ac0803d3f038e50824e9f543400e808140590001d4800c080059900321c801a080017f2d30e88028080010f022a88802008034e10509c880d00800dfd00304880fc086ebc3000030802601ef64005a04c450002a05560c002a0f6f38008a0804897000c1481ea,
  0x800a1f0b25e480203a889c0004080195b003654804e08088610059e8808c019de0003002e040007c2a784800320804d2f000e5c801e0801ab103f658803c08009e300337080c408006fb0404e880980328d8002e33fa8c06da19b638001c080a1c3001590801402fcd8002a072e54000c0adb1c0004c0e0ac001e0859bbb000108804208000d3d61b74822e0800b51144e288020c0f358000a0801931004e6c80a4b03104007007b87c0002d9d2e800120224d400160377b80038052688004caf0da0000805cc90004201a35400340803d1901f374800c0800eef27bed4802008044290003ec801c3dc104001a080050b01366080880800dab2db9d0804ea003ec007411c764009c027d7c055002fb8c001e1c29a80038080080f006d888016041724004e0800e210043808008a9b2500016,
  0xb2efe000dc080262700d30881f2134f3400140805f35029edc8018087b21100003480360803af300070080469c83ac00020800883147c108016080d8e900222c8014080266900546480480802735007e7480181d1b9c005e08016070038a0800808057d100cad0803a08097150004bc80325f16b800d608db7a500006c8032081da23001a98802e586f8c0036080008b08003550a48e1048816399000a80800e09017480816c080017b167e6880ae0a67940014081c06d00089c806aa0fef0000ea20b7400060c55180046b35884007408009a900350c80524bc930003e381494000a0802911001f808176b392f400cc01e0c4002402e5dc001008007e15a795c80300803b21002874804e080083f00313880b40800bdd189930806e06aa54019e0800b030019588342326fec0108080dd89000a4c800a08c67f9000030806c0800277009fd8801e0eb08c00cc01f0bc0054,
  0x75088c00e471ddb402640805a29020d8c818a02551800780803341074808807874ab28002c080ed65000a90800c081b3b3001748800a9c7b24000c1b171c000c08ca7590000848024080032b00e934803014a174002a3d1e6800140803fad0028f0804ebb8db40018080031d004c6c80942592fc002608000c706a7f080cc08002810e2b98804202887c03a680c718017047867800a818785802800ebe7801aa081752700023480562bb4e8000a0411cc0066080c41f000138801e08b7f01000024801203b538004a09b4ac000608000b308001d32557d9003008003370158488024082825b0001308036080035f0080ec80400804bd90007d4801216ff800032083f871000064801c081b11f000d1480060800fd1001578805408002650135f0806e284a2c0042080495500101080dc080029508003f501be5901a4080064913eff0813a0802ec1000cf480fa0800c910341888284,
  0x80018d0680e8802606dd2c008e0800c5f9814208008157ab0002ea31c64006808008bd5a262c801608020e3006a38800e3061cc000a080c14500745880540865777000060807808001af036630806c06a9c8001808e21800065c7b6400029697d800342bf4700054019d58004a21c19c005a0800337009d0080522f7594002c02d43c006a080038f214f5082c60801a2d015014801c0819f7f000f848138083ed4013e01b18000e4082d3010009d881b00a5d0800a208000e304215c80083b0b84002a080092f09d790804c0814473000708806e08cab470000148016064b30009805b8e000420852441000064803c087eb6300017c8066131a980048081792d000148801c6fbcd00116081b5930003d4802856e9ec00320800065080010d13bcd100040659b80030239c88001a08004fd00716c81e60aaf70f000008806a080cc6100300c81f4,
  0x8cf4400160803631000618801408028db0055f080700801ab101ee70801208003f50dd2d483ba08669430000d882ca0816f61001d04800e0a09b8007e3c4e4c0016a8a5c0002c080b48b0001d880cc0aea900034080290501b3788008082a2810000688006cb121400282a135c00501d066c01a81da1ec003c0808ca70047c4801a083e497000160801e370124006a0215700020080dbaf000130801eb501540052080003d080006b1ecf91006e0801b2f01def480420831b79000410800a080045503a944802a0800335020118803008005cb00610880080803eef0490288034080039709b550808008039b3000c10804601cc74000e795208036c0802033071e70828c02f8c801d6080269f024acc81da080074fdad12880121abf9c000a2fcca0002402d4c800b60f2044003608074ab000d40801c08008ad01eb2880060801091032cf4800e0801147119da0801608017e9015aec8096,
  0x8000bf08001253e208d000c080db3b00012c8012498168002c1edfd000244c21b8007008ab85700007880540800053062b808024a52148003e0c502c002408005ab515f9c802808507b900011480360807aa5007cf880ba023b1400420802db5000e40800e03c02c007e15c2a8003c0855c39000170802808000dfd15c20802608273430000c4803a080006708002f517b921061a68a85c0336038980000408001c1027c78802a080860900288c804a085e70004608008411a439c801208021af000de0802a08023f3009b9480068fb380001408023b10205a880042c6d90000608000c108000c501bf6d007208000a703a920802c28b45800346aa5e0000203155c003a2f07d8006c080033b006c308002385f7c000a02ec980012ba40d400389b540c0072080af330002c08010116e2000600b9fa002580800859002df08018080a32b000600800608017b90a57448008,
  0x80134f0754808060080120d0063c0803e08002f50c2e34800425e1a4000608002830800511013a1100782bd0400018080006708002650ce971003607f68c00060486180042080005392c304801208adcf9000030802422ebb8006801ecb8003c01a320007008006d3386580826608042e30015348162080003b080048b054431002829e860007a0802a6b01fdec82ca080684b000c6880cc0803bb7002480803408007130072d880e608011f5003fd4802808b0f0b00003c800208013df0042c8806c08b11bd0000a08004c424c800541ccfb00024031818005a08002e3006b6480361ccc9800184590a8001e026844006c28fadc000808005570c93dc801608066890009d880182d02b800080805b2b007228813c22ca70036838f9000480080006708000950a4201000620a2fc0160488d84002a01c0e0003e094774000481f684001805d9cc002001a36c0004,
  0x8009a3984c108042080e1d100323c81183e5ecc0080476be4003625e1f000100811651000150800602c01c020c080108728745c800402787c001a08003fd1565f0804613398c00480801795035afc803228537000160a6667b00000c80080803a4001e04b208001808dc58018cb6945000ea080a2a900758c836c02e14400de08005f3777da880de08011e700158c809c21e5940004080e07b00794480240802fab002f948020081690f000494808808d860b000054803c080319f02de34800608005cb00cdb08054084fc2d000288800608043eb002bec8072186288000608008691151c4803c60e694001288c4100038080023300bf2080100817ee10000c080ae080bac1000264800208004c193bde084da05581c0264071a4400048df1d4000e04f04000060c841c002e5981b800120800c89002394801e089a1800244914f00018,
  0x80002f080026b053ca1012208015830037b48064080254306bf94803c0806c590005dc80720800b2301e04880603ee6f80014067250000408001d3010728800e080ed95001634802e0803e0f00e6d08060051090002c0816d2f00201880407de0c8000e144334001613923000861e880c002e0800115033588803852dac800d2080049d043bac82f2080464302b1d0828e9f3ccc004808008dd01988480142b369400840801931062e048006080abfd000f08808e0803a67055cbc80cc08001bb026f1c812808eef1900001480280800fbb009bdc80b63e17e800340802fcf041b8080140800e09008198801c08004a9014b20801e080202d01196480381f7294009601b3880006d7ce6c004007c0d4005008008bd021a4c810037e1ec018c081e38f0009248014080089f00521c80a808011593ea5d48084080045500e20480160800a81b54f88824008016c3001c688032080f22700022c802a0801bbf000aa08018,
  0x800aa901fcd880c608000a30f1e8c801c080100f0045b4804808013bb006dec801e01a47800120800f6b1d15ac80180807133007a4c806e05cae8005208003e50904ec8072080010f00db30804a0802e250ab1cc80167ecdb0006008001d3011c1080082e2b00000623a13c0024080010d0128cc80de084dd17000130812008006a102afd0821a08000890800115086b5d024e2867e00022080247f0123e480089c9ab4000a080c7d500034881801c7ad8003c080017f080026908f4010018063ed0000e0826251000194804c08008410042e4804808002f504a574805a05b6f800cc080006108acc082f6080b173006574801c08009a906516c802c42efa400288d3c240008080016100bb7c802a071530003c080d7210002688036080016701c0b480060ee1e000240be898001c0589e0000c0810033000168804e0819507001efc800208011c513d9688040080ae130050b88056031114024c61abf40142,
  0x8d66c011c08602c9000124822ec56d080094080017b184890807208003b908a1a480560800017080004f9c680100c00808db5002c808016052d3400420800955014190808a0802923001a4c80ec080c34900137c81260800c6d0a8a588018083bb8002e0675cc00561c27a00058080f5fb0001b0802a080a6f700171c80c808eaf2500004c831c163cbc00b601d2a800fc08003ad470b90819e080085f014abc80364b2c48004c088b1710000908060046cb0001208000a703902480da080067f02c7b880160813cc9000b94807a072748001c53910000240db5b8003c08003cb51f840803808023ef000a10801c05bea80014083c9cb0004908028d4802000063b580c00780c0054009c02823c000808053ff011a14801cbcaa5c009801f3fc017a08005ab0c9b80805808000530a377080660e921401200e58b400fe08059ed0002c880345338200044,
  0x800bb911dea080c808020c3050d10807626f0340012080011900e5808020057bc0001e1fa0cc001c03acec00020811255000118809008010bb06c00880b80922c80068775598011a0800e59006334800408001c1009f0c800c08001bb4bba54802005d1b40046080103d02e9f880e408039ef001680802c05fe78010094540800de08000e50f8fc48132080e98f0003a8805a0b031c04b008072a300063c803c09567c000c34ce0c000e0250d8006c1f3250003002995000300643300018080009708002a10d8f8100062811d400601a00ec0006023528010c0a37100086066074001208005e72c25e0805e086e2f100017480120805f11009a80807a0800a395d1b4c812a08004cf00862881ec08014d5022260802c080074b003788803c2c707000220800b3f0dd1b480260801db300b900808203e274001e026ac0015e080305505d6ec80dc,
  0x36c680034160d100146080110b1ba664848a08000ad0627f0803e13312400240d36fc00480897d2f000064802a080103f30d5e8803082b56800220592bc005a513b70001208076550021cc800201bdd8001c18681000b408011a100202880420957e4000608005c908005d50044b9001a036ca400ae12d9b80078081495f001d18801e09759400280ca79400bc080fb93000c8c80ba0800a13002a4080ac08006df05101881bc08019b1005850812c9f50b8001808001d302d1f8800208261eb00008c80300801fd3002c54800604ecf80058080096b00eec8806c75c330000c70cea80014080585d0003508096280d3c00a604885804a00eebb80094050910002a0270b400142a8a7c003001a5f400a82b9484003c137c44009ac1c1580012a19e7400480806e15001494801a0b983000b8,
  0x538bdc002809ebac100000c801e0800b3f002c4080020a8fd4005408003b9411ebc800a0801d7101c080804e08022a30ae78c802005861c0010065964003208000891de52080040804297004638802c0801ab1021f40802801f6b0001a1dc15c007e08012b500104082a008119390001008240080016105828082be0f841c023403268c000a6c47b800180849df5000138801ad9eadc001008041bd00ae2480440803ae1000a54801078e61c006e63f980000408086ef000c78803808001b102ccd880105c3d48002a09fcfc003c0800fd9007434800c0814c59000f0c800e0800ad9028798808408002a5015d6080220ad07c00243019d40032a0bb30001608f55b500002480060806f83004ab8800e08005ad0026e48016080386f01f8308012134a6c001e08093a70039f0801e1374e4002a337c8003b4137688000c08013c30c7800805608bb24f000014801e,
  0xca35400480f44cc00240809ff50003d48084082e62d0000a48052080013313bab0800e0800083083ddc804608008292155c88092080146f0592dc80420800517891f20800408030550131e8801802470800660805f6500344481c2097d8800e4025d7000960800a7f00557480d2080006502acc080f01687200480080023b0311a0805a03206400543cb2740026031238002aa22624002846626c0006080032b08003df01a569004a083467b0008a480726c2630000a15f8ac00680801dc50024ac803008007610042a4803008609c700002c80a2080025909d648805e027924006e0800137080015d0378b1000614b75c004e236788002408127b700416080300c5540013ea94b4c00220a74000024080728f00034883de0801b8303d464803c0800067080013305bfa500200801d390012c480c405897401d055f124001208005cb0cb098807697d37c003608013d509912082ea,
  0x1a200001cebfc05c01c0177a740018343f5c00980802e97001c6480760c3798009c08040b7019ce08180276420000c3edfa80038670fe800c0080c1bd0005f88066221e1c00c60800ddb0b3200801c03ed78001ea5c60c0026080389900c74082ee080268302b75c800a080024b26211080380800a7f05a4a0805e9eb5540096b2f0f8001408f03fb0000108004a190e8008a080c98f0001a4802c05caec002e08030cb00ff0080900800d2d5f6a608056023fb4002808005cf976a1c803e080468d04325880481a87c8010808246801da6d115c000c5eeca4002e080040f003a20801e08022210134ac81020827f950000608048080003d382e308030824bb00084081a705000618806608015050014ac8030080074b0725c4800e0523600094080016f136db88288080ddfb006d3881f41252000046033c840014072fc4000c,
  0x8030e5005a94800a080011b01fbf0800c080c22f009588802c08001eb0800269077b61011e0747fc002a01d2b0013e08006bb696d74806e08001c90195c8803a080023971e61480540da424000c0a5d8c013a3865700246080024b21d5f48082080072717868080a4297898018c01fd60009474edb8001a3b2a6c003ac8bf50003e0803e8100246480a60298380026080384b00a71480160812175003750804e0c822c001a080606b0005c0801208045110026cc80a608087b300d350803e38acd4021a01ede0009008000115a7e0080ce0800283080045501121d03ac08c11b1000054804812b40c00a4080037101e6748064024864005a080f1af0004088026080088300833c80520ac248006c080321d0617d08062b5b8b4005a913d68000a08000b51dde7c803ea2e8a8001e0400e4017a080374903eff8800c0806d7f0009e080b208178610001a4801e080202d1095008080,
  0x9de2170000088004080f46300036080428493540014080c41f005254811a0abb800018081e9f5000130818a0801a870d2f0c818c5ee774000808263b1000c2c803c0800a3100541c801c08001f708005db00d3a50140072d1c003002a8bc003408003a11b867c82ca0800a9f006078809c05d3900002099e5400160a0860003211ae240040116ed400420801d751764a880ae08019b50008c480ec08000f1012c04806c13bd9400a04d487c002608016e1072560801e080050300ae74806c5fe4cc015a0525d8001a085d3a300006480843da68401f203621801687f3ac80180080101f0218d88004314e20002c7360d8005238c1e4009c0802ae3012bc4800e0803ec5037ed0801008022750eb05080546add18014408003fb00c9c080986bb570000408212950002e8812204226c001c0443ac001a08c7e80052080028149b5c48008,
  0x1f2a4000a03d89000d402da28001e0800c912d5bcc804608068b10076208036080006b02175c807808118bb0033fc802408033d3011f1c800c0532d4001208006d9267780808a08000e90147cc839c0800dd501aae4832a08003f105292081e008005570bc5e0807a080a40f0001648028080008902b0ec800e0801fbb0014c080180e2c90004c08022ed0014e88014080069d00b7d08018af70e00030080033b2b1740802808002d7024f908014025e68012c3c70d000726cb4740018095976f00001c803401b06c00aa08175490000a081a21a793c00666c68d0001414ab18000a33f504002c25b8140006216970003026f95001d808001d30104a081100810049003ec082c80800161050610815c0800e270055f880c00800cb30ca8a88026028cac001208001670800175041439012608082bd00d81c80582ba45400380809e6f00016c800608e150001c08b8a170000188038,
  0x3a5d8018609609c054208003a1040fb8801c0e3b80000290d81c004208035bf0041c880160451ec01102405fc002217c5380006233f4c001e673ce0000e0a6f6c0036082b7930007b8800604754c002827288c002a08016cf035868801408011a7000dc0803c0803e650004d880180803db50074d8800a08066310003b4801a08000170dccd0c004c6fc4800a4064d80009a4cf8e40122878768002e080a289001d3486a408c8e7500007c8004ce7d14000608079d5001c5080b08a6af0000408023ad019638800c08001750800257070531003257358c00be08002930582f0802608226df0001ac801645049800a40852531000070801008000670800233022831001897d160000608001610194c48054abadac001e080052f3a9230801808014450fe640800c08015250f9fd8801208052b1014364801e08032ad0013988020da64980012,
]

theorem S0 : RSFrame.seg 52065309000000 52065309997096 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010510004104414014510504504400010510500514414114510004504410104500104510014104100400114410014410504514400114100004414414104110104414414114500504410410114010404514004114410104114010104110400114014114500004414404114510004004404100510504514014014510404000410014400104510410110500104104414000510504114004100410100510414114110104414414100510504514010515515101554545155514555555515555555555555555545554154554555555455545545555055510145554545545555155555555155515555555554555555555554555555555555555555545555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065308991808 0x0 D0 7594 = true := by decide +kernel

theorem F : RSFrame.finOK 52065309000000 52065310000000 52065309997096 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010510004104414014510504504400010510500514414114510004504410104500104510014104100400114410014410504514400114100004414414104110104414414114500504410410114010404514004114410104114010104110400114014114500004414404114510004004404100510504514014014510404000410014400104510410110500104104414000510504114004100410100510414114110104414414100510504514010515515101554545155514555555515555555555555555545554154554555555455545545555055510145554545545555155555555155515555555554555555555554555555555555555555545555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065309 * 1000000 ≤ n → n < 52065310 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065309000000 52065308991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065309 <= b) (hhi : b < 52065310) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065309 52065310 RSData.cov b hb hlo hhi
