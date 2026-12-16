-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_46_b52065153
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:33:06.106653+00:00
-- url     : https://prove2.me/submissions/b30bcea8-d787-4a84-a942-526f9bffc3e8

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065153. Every even n in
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
  0x433f800621bc0c4001c0a9bf4f00000c804810cc8c002a0ffd6800380800125016d3880180800dff51a71880a0081e3a90012d880240800d3f0242d0818c4282980018a72188003e080383301facc80462bd400008405734802826c6dec005660fe7802c808077d500526880260966a400300e5cac00f4328e54001e508248003229fc2c00122577e000b2063ef4004a09bd379000008801c08005a70069f0808408017410a38d8800808007ed07bdb8801808007450029c8802208001f70106a480b0023594003608005f38ebce880060800b03007084804208005fb2c4ae880360801a35000b5c800403e19c003ca378ec003603b550001408005150037a8801e6dd46400a823f794001e80a7000012a920bc000c8cf92400640aff8c005a0833715000078801408001512c8760805808020e300b9d095fc,
  0x1e88b8005e08a84f100005484a608001cd00bd7080129d3eac0006080b9cb0003e0805a06658c009a656ec8000c30f120006871b6900078080109300cbe080040800301023448801e0800fd30c3a448006080d855000b7080060e8d4c002408002ab0808a480120813d2d000b88806e1503d400340800f0700837c80b6bf4218003a10764c00780813a8f00021c806e08080a5000a2881a20ab906f00000c8036080064d00e118801208007db013efc803e08001fd02eb98806a02280c001a080152b0035f0819688386c00200c8e245000004848a035310003008080bd00837080120806cc7001d4c8032080166f017c78803008004b12a5c78800c051130003008001911194d080700816f0006608003f51199f482cc08138cd00226480fc0800b6500ac6c803a080004308000d30ef0a10006927dec00260809467000ba8802a192fac000a0802c870026a0800608001df16ba5c80a408009053b6374803a,
  0x8001a3080022d00cc290010080fe8f004b48800601b9cc0054038c7c0014080018501828c802e080804100e100803c08003351a2548821e080a2a9007024812403e1b4000608000fb048828815e02353c026e04932000020800d1303d894807c08169f100096c801a0800c61686f3080285d44a000088de77000280235800056080aef50001e4804063738c00020897c310000b080240800f4f0bd4e8803a08005d100e6c4811c36281c02100809221002b8482b61af370000e2235f40052080154313a1f0800e20b604003008007d30077448076080676f0036d8802a080266f000aa4800c08007c9014db4801e8c4c00002655708c003a0810dff004ec08012086783500002481102cbdd400a219f7c8022e01c534000a08061e1004c68800808003ad09df2880e8080562f0009d88014080009d435bc08012081bbd70000a480160200d000263ed61c0018082dbed00005c804e,
  0x81a11d00012080426480fc00180807beb001854801e01eed0008c0800527010d4880ae0b992c001608002871a4690801e080fb4d000d5c8008153afc00460800dd303ef88817c0855d0f000040824a0a1b5c01760800f53001ac080820800119167a3c800202c998003c080008908005ad029a410186080023901070c8066081227b000e1881780800cbb00802880ce085830100007c801011a15c000e08329ed0000e0804608000b501f5b480260a9cd8001c08001d300c3f08050539710000c080028300d508804e080193303965c80169f363000246acff80066054eac0054081e4a30004d4804208027ef0013b084b2081ef3d0005ec800c0800d03007a8c80580800b5722ab74801e08000718416f880ce155524002a08793e100002880041cb990008012203001e608002590510dc81240805c4b000ce481163ee250008e0800e2706e5148008080497300bbc4802808004812f7b4c803e8314b80030,
  0x8009ad080ef880c00282d8000c080068300b5808018080189b0028b08002084f4bf0003ac800408002413ff7a480c208004cd00394080960848007000134808208006070033f080b421c978006615ea3c004a028b080058080e6e300256880920445f4000a1d12a00192080065501cb24822a0800cb3001aa8808a08019c70025dc80ee08001f3080031d00949902be84dee4000808004b10464ec801c0803cdd009d2c805608041ab01b3088120330e9800160801df9000b948030080082902f3c48066080078d04b8d080560801237001aa48012a7a4a000fc0800b2d001c488034080be79008640800c08281ab000c78801a08000c107a6fc801e154e880046080006d3a18448012b81bc800560800bb7081acc80600837c4300044c800a08308210009d881ce0800107080037104b33d02f62c7e0000ee09e874010e03c858021829f1e8005408b1300006080a2290004e48054d057ac002407634c000a,
  0x8001eb512dec80b2b80b7800300805a85006fa8801802e69800440800e210517c080121e50a4001e080135727aca0800a0cb3340032080006108002bd06c06940644b792001ce346d7c02d80865f6b00023c802408012970043dc818c080950900033483280811da1000204802a080131903a2f080360b268c00320819111001600801e74a574003c01bee400100800cf1006c848084080004308004e104350d003208010bb0ae440800c080048b2d9a48804201f2340058042f24009c0e40240008337ff4001208024af09305880220800c8939c174c0240802b6f000d5c808c082508d000dfc84c808027b901f1b480f01851d4001e080065371358880285bb0d8007210000358f74bc80ae01e88800600800593004bd88036080033500753c8008053b9c00128ee5c8002a080067fb3f77c801208031430008f0807008614ad0000f0807202cdfc000808042d3001b0480580cca74005a,
  0xf8a6400180801ac900112480600ca09c01021ee9f800b408c7a3900007080520816f9300165c8086bd76600016080150b00468c80986b71940132027460019e085844000a6d9950003c793f98001e02648400a20804a41000c7880ce080598900a58c82ce04b4e0003808032cb006970805831cc80001a0f50e4000408022250011348012c130e00020080029318d16080460287640048103cec011c0bb507b00000480d805676400b4080094f116aec801008000b3176a24806e7aa7d8001c080127304404080380800f5b1836b0803a1b177c011a08001f7033b888224080429d0008e083f432e0c8008a46db5c001e0996a800140267800016080010f01dbbc8024080097738edac8012113ad8001a08005d117498c801e1427480022080a57700165c81c808011c300183c801a080274d0354d0807c3c1b18009e,
  0x80041b08007cd00452500620802e5b0012b0801608002ab7405a4804e09d5825000018805008001cf027248807c04e150001e080078b017c4c806662c508009c0801645001ef080540803c5303b56880300801cf300640880aa02500c00304dfe54001c02a09c000c08005650075e4800cb2245c00a8080dc6f0012848008080d7ad00322c8010080008301ed7480a80802c2f03a73480e408000a706129c823a0300c001020831c85000774836c9b19cc000e01bc9800060252340028051e7c0062080473501ca6880346e70c0006001f680007a0469b4000c080078d1fb2548024080251900067c801205e8c8000c06a810005408016a9006b6880546f5aa0001e082017900022c801e0c7fb80028065088001e024834004208005cb017028801e56aabc0422080f58d000c388006080038f00b17c8034080077384bcdc80120800823003000808c1c88c8007e,
  0x80075100e280800208003df15953c801c080008b075da4800208001a5024a408054080cf3b005ba880ae080062b0cbf4481242afa44086408028bd00177c8038a7861c002208006a103670880240443d0001e092f34004e0802c93006cd88038073508002a15002c001808109e7000afc803c08031a9004ef4800602b520004e3f3274004c080134f00528c8006080047f0079e080480905c2300003080080c2b000004082d11f000948801a08000b5a198fc80160c9b8800b6033ecc001e01acb000720814f3b0016dc80e208006f10074e8807809c1c802cc5da34003d8823af001440800c6d0600588064080005903d74080540802033004bd8803c08007c3004fe080069bf16c00c00801c8b00281480027e8110002e5ab84400420808df70112508018080011b012300803e0800095d6301c80480c1b3400300a411400700809aeb0003cc801208004071639b0801e,
  0x8ff845000020800a161ff400083cc9dc00162eddf000a80800a67002400803e09b7040088080003d149b8c80205266940016dbb6e80026089b02f0000c480300801223000f14800c080214100650c8096081ec8000c0890000004b358d8000c91dca000120800f5304f74c80020818fd70002f880542515f000761cfa4c01520802c9f019280805a0297ac0442080002f08000c1ad99b900080803a51014b88801e73c264000c08067cd002e54803a0800dfd005a90806005f6d0001e0807e71000ccc802608025bd06e228801008002cf0d96388038022618026a0803a670009f480fc02773400ae3242f0002ed40e4400120802441006510808408001b702e368801a3a55fc001c589d34002a1d74c8000e086ed2b00002c801c1e6684002a08000e91be58080780233d00078266fa000060804c7300e9348086607f580004,
  0x65aec4007ec0d6e000b6080c90500043c805826604c0012080181d1507e08020a38c2000520800d1301700480121cae08003c08000ad037aa080300816699001d4080320800b03002834804805981c05400838fdd0000bc8078080038f02f84c80040805617010614803c6b71bc00060c57900006264954004e5f470801a008005114f3c4881c20805f1100d2f481440807d0900955c805e08008410127e0805c0b92e8004c08007f70195f08018080015d8036a0801a0f8944005808a7d40002081056b0008488040080016108001fd0134b9003c15594000120815d930003cc803024a3ec002a46b468001e09b9ac003808009a30e029c80ca125fe8005a080003b18aefc800806dd9c00e203bb2000066fb88c003c0807d590019148032377b4800040806e77004d708756080043f0064d4808c9fc934000a080098500d518803e3ec29c001e,
  0x80010107e5008066299e9c044e0801e9504d598822408002833359f0801e02605c003c08b996900006480160802ea5002010801a08085eb0040548064080e9d70001d48036080e7670004c8800214f824004c0803f37001dc4801808091d90071f480260802d430020b0803a0800bcb1dc96480a80449c4005c0800de700aec4802208083e9001fb080ea082e7b300044480ce080071f00ea4080a0080136d0682808116080748d005fec80a008000a70eba04803208005d501673081540803ba70160c8809c01b8d0000e08008ad01f8dc8028080074b9ab51c800208001610398e0800a0803d1f0015848038450e84000a081190b0006188048080028301534881460800617049f6c835e080003d08000430d02f1005cc066f8005a0807577009bbc8010080f77300039c808c026a14008e051270000c080014b08003d10101e900060800ae5002d8480500800e7d001c6c825e42c49001b60800dc700707c80060805e450003c8800a3e5e84001e037a880006,
  0x120118011e08000e9065364802008000e511b0ac8084080631d0003bc805826b34401920800de70030f081e80f53c0000c0802b7b0451b8806c08002a503d6d08126ad55a40012090654d0000208010040440007e950f9400680818f3b00013c801e081636d0018688004052d10002008177a70002f080b408594650001d88018488f98004808019b50c1fe880720813c7500011c815a080009526c91080260799fc004602b3f8003c48672000aa080684d000a8480521a84e80080249a4801ce02123c00340800f470049148014080ac1b0079fc800c08435d300013c800a2ee150001e0800a6751ecc4807274109000de08001910535d4815234063000b4080078b007b28807e07a5b4004c0800985bf5e3c804e08009a903532880061b3e34004208008ada24248801e0801d0901269c8032080149f01bd78804008005270082f8805a088b0670000e4801e8d18a8002c,
  0x800107032208806e080700f0003d4800410dfdc002602e2b8000a08037c900048c803c086559d0000fc806c08010af00102c8026577b98000c04d6c0005a0801a6900100480c0081297f00049480280800ddb026a3c8006080004704cbf0804210b9fc003c080065b11058c802408049970065f4805008017270062fc80044a6a8400080549a401f222015000d206d4d4012008000df0152bc80c408001f38bbc84803c18bf3400060fb5e0003058b90000380825b0008808778001b808006471d2270805208023350073a4814c30f04c01982305cc010008014331ab9ec813a0c5390000a01a274003c80589c004e0d28e8008408051350003008026d78994002208018a7042ff0816e08004c10249b480e05eaa8c000608012d100705880347a8fe000803ac0a000a008009fd0808e080302f8d400020080095f0caa80800c,
  0x8004fd020ee080362bcfbc001a100002f0532008018958b500004080019108001bb00a4b9000201bea400160800713006dc880320beb861000004805a0802afb003080804c09eb779000018806e08000650242ec802a0801b050614688052080028104d61c801418884c003004874c001208004a300504880ea237be4006a0696c002d208017b300fe9c81e00840d2900026c80de297860022e080266f000cbc80a2081c4fb000200807808000e5022cf080c008018b3006cb0802e044cdc000e066ef8003c077360003a078d140030080033501c1c4803c08009e30744b4800c080033d0569ac801203130800440fe93000480800011080024b196401004e0802d71000c6480221382a0007e080300d000d8c8060080636d0255b4804e18c9d8010e0b9dcc00c601f4a0001e027ccc002a080b939001cb0803e080028d293bcc8202cf1dd0009024999004cab1ab640052,
  0x2ce008003807074800400991213000018801edb62f4004a6ac678002808001eb02f74880201b9218004e212ddc000c080f911000ca4805e0823add0006d8800e84082c000c70b56c000a07f1100054056fe8005a080036dc059ac808c080017b014b3c802807f14c003e0800eed012430806c1289f800820897ea90000cc808402457c006e27be1000460766ec0258080130d01b51c81f2080083f002010838606406400d60800551018e88804e0800aa900ed0c803e1217000054025988002a48a1fc000c097067500001c80280574bc000c70a7b400321fdb600054158e78000a35f70c001808005e7006b64803808844190000a48048304fe4001608019ab053058810a080033b07a324806a080120d16e5a080622637ec02da080044300acc88198019b1800a4388ff002c208005570b93348186,
  0x591ac007e03dd00001e14f61400220800257027480801e080028198d9e4800c137d9c003601efc0004a444a9c001804177400240ae16c01aa0800eb701fca080227ea43400422ca618008a0800f53001adc807408001eb077b7c80ac080118300459c80320803367017020802a035e3c01000802eeb03987c8132c9cb580294080023b0585008294080dbaf00022880a408075eb000310805408015670045c8802a08de0d100001c801e0ed998002e10f46400360801d9901bab08018080101f09a620808c080206501bcb880d608001619a863c8042347a18000e08046cf000754800c080248507adc48030050fcc00600806c5f018f5c80160bf478000805f188002a02614c019e07ae280112081c39d000114808604fb88014808008bf001ab883d808010510036a881c208002d7164c94828404636c005260e7a800140808215002170801c,
  0x90ed21000044808808248f50003fc8066080029502a22884bc080008303b1c08072100008b27bf4c800e0cd0c0001602328c0008080103f00ad2480420847f93000080803c08003fb006bd880180600f8000a0ce5740222845e80000c080004325c3f880149b4ec0003c08001df08005db00abb900120800611a14c7c800a0800c6d071f10808c080d211000188800408029d70384908030080067fa66cb08050080073700569080900802db503b4b08006080017500fdac806c080019102cef4807808006df6d007c8322075918023ac76e24023408059bd002c34804a080f2bf005198800c78ea1000ac01db9800f60802353008cf4800e434ab000060801475003a7c80280801ddb00266480140854fb300002c803408000c11ed5fc802c08038dd007624800a080010f266208801e2bbad40026025790001e080ada10037e480300d807c016c0c49d400320e39f803ca218f34026a09e550001a,
  0x808f3f00c8e080240804357002488800c080011b080030103a701003a08001fd16b0cc803c083a7ed000354800e08636a3000058801c0802113047f40802a08026270011dc801a55f5b800c0080326b000668808a048d04003402a4a400500e7b6c001808001d3032054807208017a5133b688052320dfc002a0819a47000330801a961ce401b40894b5900009c81b208b4be90000b080040807fed00b1488032080066504eaf4800608002bd6001b881501a000803e40ca0d0004e08073e500056c801605647800122df54c00180832647000114806c0801093060c0c805443ceb400900801df90e7084807408010b103eeb480ba5162d800362399ec00042d048c000e0809b1d003a18801008004690046088078320ad800020800259008944807209851c50000108012330124004e0800071518fb082340810a7b000278804c4344f0003c205d28013a0800eb1001f8481666221e80002,
  0x6b15140006041bd80088081e58002c059f000016cdcb0c000e25c3e8005408034190011b0802208001d308001e70472750066047700000803727000660823167000074807c0800dd3020754800c0804e0b0191f480aa081893d0001408090080085100ca60803608711bb0000ac80520804a89009150802a08032f300141c803c0800c5b445adc802ac45b1000cc080032900fdf882f408000c708001910b7d51000e0800b5d0051ec805e0800b99013e18831e18dfbc027825dc84002a574c5800ae0808143003574800a080b0410001f8803e0e769400be08002830a8930802a81a6d4001408001eb0c813480240b521c0042891508004208477e90001f4801c33846c000c0e02a400324a37b000280800167148020801e10000ad0f0d5c8012049e000038802f10014a080037701aee48100080004f0387fc80de456540013207f05c0498080f4bd00411c8026,
  0x802fe7019244805e0800fef03dbc0805071cc600078081d0f3000470800a0802e3306ad1c8072080247f005ad8809c08004c70d998080320805b6700040c801e08022a3003a60802408027730696b8802a03110c0042080576100934080160391d400c608079730094088038080187d000c8881a8036b8801323a5f3c02700820bab0001148324178ee40044080bce10029a480dc21663c00300a63a40032075d180006086e26d00005c800a1497a80054080e3270009308048080017f03c5a0806e3fec240054032e8400427405b8003c080004905dca0801c12a398002a0806a7b01188c803e32f738005a0808af5000934804810474c00300801091008834800c0cb384000a06cfa8005408010f300d4a08050099640002a0800283065aa4809405775c02a0080024b03d19483f2083b12b0000a080300846ecd0002c080360801d4107e3a4801c08012d140833c80d4,
  0x38ef4000a07f920005a0822555000714800603c660002c0890a4f0000e8821c080dcd50011f081440873b8000a098673d000024806674aa08001a08007c3077bb4803a59904000743414680270080a13500b3988010b2024800360801f7500e9f48006088e4cb0000608030090a800008100001f8237f081ce08c51c01021a4eb0003a08023f90006e48018080016703138c804e08000c1080015d094a71004e080043f11150480561eebe8007e0801b73026ffc803a52a088002a0800d8d00df5c802a2965500048a22ca0005a3cb90400f608005b3557d0081340e0d68001044443800081f2538001008165ef000138802a1ac99401886e2514017808a4a9d000054803603c4980074175be000b8080089b13e2d0811609829c0214080010131cd94800c019a7c0036280000308000c56a0ae9409808cbad30000288046080d6c300030c8050,
  0x4428e8000a080298700056480368a8538009c0800095080033704515100c00201f0017c08010f3005138801c0800985267b40803205a62c0004a83f3c00e0457954000c0fef24008a0df978006408036af00bfa080983eb250001c0a0c68000c082aaed0001e0803008080ab000240802c08007270431a880760878d8b0000b4850c0800a21009f5c800c1eff4c00360384e000b8080010f1f4c10801a021604013c1ba794001e03e17800240800aa904d1c08036080bc03000e648036026bf800d804069800fe08003a900520c808e080115909d620800e080d6430005848030080011501a954808208256b500012080080804c0d003d9080700800bf500b2b0802008009a90c8c90807608001b11e1164807a0805ae501faf080180803f41015e6081c607836c0188a885dc00a8b51a4c027608028db0099f881740937053000020802209327c000608025cf0008d0800e,
  0x800b51410da88080080211300acb880480b9b88004215269c005a084e295000050842c01b658021c08044ad00040080360c9944004e1f3bc8000428b930005608bd829000014801608003350102a8804808e128001e175cbc001408004bdcef79480820803daf00486080180800511027450805c3e8708003c01c0c0003a07a21400a214ee480012081354d003a8c80d40811fdd0001cc818008519a700004c80040894fc000c08010b119c1ac800c08002bd012564805a173670000c06e0e8003208251210003a480c60801c8b08f018804c08005f38e4550800cc3c738000c0800da35e368080663e2d7c0006077da8001208007db44034c8006080031362737880060805a9d0023dc80300b741401e608003d10039c084280fe450007e0801a2f001cc48072080069d1c0a908036082cccf000214801c08001af029bbc801208039dd001b1880b6083c71b00017c805a,
  0x80052700efc4809608007ed5160a8800221d94c009c080431f000c8c80f4080017b3e1e7c831408002b300eefc8136080005308001191303810144056988004e0813c970002648084080564b00066c8086224e88003c08033ad0059508016080d0990018248014081cfbd000b2c8052080402b000dc8801a08003b30057ec800c080655f0039448004080141b01934480441d8654000c3116b400400a945c500000c809803904401265efa98004215f98c002a08000ef00f130811a034934012c02896401c6080167500ce58801a0800de7005b24801202b96000880e95b000240664f801089ad3e80122080502900192480100800b2d007674809016677c003208059bd006bf080d608002dd0fe10c800c08007e100fda480260806f1f0002c0806c080e5800280816723001248800c17be0000ba08031430024b480de08062270011d0800208007eb28730c80a21325f800d00841eeb0000d88048,
  0x800bdd2d1d10802a08006ad19f7c4806001fa4c0002061a08001c08002f90800977004a4100180304b00006080463300051c80060842f1900004880c608032630016ec80801a057c01800556ac015a7120c800901b4b48001a4cae3c0078080a4d100017c80fc0c8324004c0802c4100c114801e082df59000138803c080085901cb90807208009c7032d2481fa3b6eb801060886fb70000b480e4281b5c0068080017f2d2f5c802e08690d1000048804208176f30001148032076c10000a0809199008c7c806201ae58013e082345f000064822e08016d32627c080463327fc00ce161a6800100d9d28000e080044f012f04801c04dd0c0050ad0dc4008408010fd1bff8c80100800b1b00d764806e055780001e07f594008231d1c0001808158ad001ad08006080179b006fcc804e080147500643880140810d23000340802e080036d1bf99c8074080031d205b5c81cc,
  0x13a6cc008208001b1080028d00d2d900f008005770140b8800608000fb0f1914807227c9d8008007f3e8005808006f710f6f8800c080222103b610804403ed280018112d98001e081f3eb0004f4801208487d90000688078080202d0455c8801e08ccb3f00002c8006c16ea0002a08096e50046b48064080042708004d5007d65003c4a09ac00aa0800fd11969288058080022d032268801a082c9710007c4801c08025b102928c81400800175d30ef4821c911e4c02040801b250025ac8354117a9c00487324fc006a490cb0005c11b318000a084099700003c801208003b3080040f00ada1000c01a1a8000208053ab000aac8070ade86c001808002bd00c69c807a0829113000280804e03bd7c007e08004096f2128806a2940b4004a0824319000080807e071d0400400734f4001e8b8ee80014080081507e560801c161fb800120801e010017ac801e0802441002238800c2036d00030,
  0x80040f0095fc81a408a267d00009480240800b29001534802e080006d058f2080023494a400a608033eb00153080665271b4006c08018b90014f4800c081387f000834802c0801ae314dae4802e0808d370001e080120204e4006608009add26270800e03775c000a6ef700009608005cb08448c80120800b3f0966f0801208008410022748020081b2d50003dc8352288948001408001a5020680803008006858b6820809a05802c00cc0801d5301bcb481f8080364d0032ac813e082089d00025880b40813a69003480807a08d214003c160204005808000c703276c80c208ed8bf0000208064080562301afe8803808005cb005e88801804f2c8006008018eb00bd88803608345a7000094800408a885d000054800204eac0000c2e9c28000c08008ef017030806414b0980018021b28002c09274f3000040805a08000fb01b40c80160800191035e20827e02698c0058180000b264fe4836e08003a90298288006,
  0x80013908001f706addd00d40800e7100714480cc084411d0000bc8118412c1400e608004c1072ac080100b6fa00014081e7eb000098801c1191c0001208001c10a3f5c802c08002b30065fc807c0800d1f5cbb848056070ba001a40801d7d005468842a080004305d3cc80983eadcc005808149050000b480960801169009588804808a82dd000018805608062e90004ac8022080016f08001b1044929006008000c508000fb4cb0d9002402a9f0001a1285540018075cf400cc02e4e401380808d9100247c8030080043f151fcc80640e8914000e08080e10007c0800a080007f064c14804447a96400840801c1300084480be08d8a0002a0afd94005a0b35f8001a08011c30373fc80be0800ab5125c2880a80828bd30004f8802015ec08037c080189b043fe082724b80cc008808ea64002608000a708001d302246100305952400084080c5ef000cb8802e0801ea10010bc802a1800007acb6d8801e38886c0080,
  0x8005cb48f83080242014a8006612fa1c00820800db7041cb880500315e8003c33ad8002d005ed600250080303b097ec08042080673f00191480664c7d3000123e3ab4000e0802209055bd080220800b7b03828c80180800fd900582c801a37a7c8000a08104cb002e44807a40e7000004080055d450d6880380802c0f000578800c026e1000460805deb0253a4823c080841100082480d608002bd02afc0801e0811cff0001d481400763340070080063d03ac14803e0800511003538810208913df000064842c389714001006a17c006e086d3a900017080280800fd1073800801a080098f00710c80166670e0005a47fb14004e08007db054ab080b408000677db428801e0800e7d008bec802008002f5078b8480e808002590142d4800e043b8000700800737002ee0803099b940003e01bbd400340f11f4004e388ec0003c0c59b8006211da240004,
  0x807ebb00041080040856f8001227d8cc002408006410051b4807a087aaf50000288072080040948e4f48286080046900a75882f008001eb00b5d88010080389901a0588446097f00300001c80100802519000954802a08000df096708800c5017e0001e55b03c0012080bd71001680802a940d34001a0800eef00128880060823eeb00077c8022080037309aa28800c09f8d0008c08001a308001d30570590046026a840002d0ddc8000a08011e704404c80380809b8d000bd480c40b39f4004e020ac0010a11e204004c05af84002c0803d1f001b04801e021e000052100000b621c548050080130d00466480be080026b0f294083b4080207d02f8988018047c58003808016b5001b28813c0802a8b003b408210080008902fbe080020ab6ac00280804db100c09c802608017a502ec0080668b2f34001c080013300cc6c80440800f0b62c71c80820f02d00096066b34000808000c7085ef48042,
  0x8000a3418880803c49a0d8009c0e0a7000f41d57880068063d48010e0a7e8401fe0800923002e0080a8054dd0024c04c9b800a008001d3080024b01be890068082202700017880700815001001f08800608023b1011634800e08000a70800233036701408203c0fc00360800b1501b9f08006b879ac0038098ba970000148064a2c7a4003004eb7c003603f780000c0800dff07c278805408156a900054080200525800052081c513000e3480ec06470c05b6036fd8004e03fa2c000e080035500b6e08066b2a9fc002405d73c0004080b45b00108c800e0800f4f0100a88216080037104e84480fc28664c00880800923106cec800e080050ba76d38802801dbf8001a0818ded000d84803408c8a2b000084807401d8dc0022164c40001e0d7ff4002a0800557005970801e080045d2b61f480240859bc001e081861f000ff0804a1409bc0006,
  0x2849380088080655f0153a8811016dde800360818f370002d48076080010f00ee50801a080fabb0002848004081be87000144801e0f5b38008a135ccc008c080051b18a7cc801e0806f7d004790802808003471ad42080360818afd001ecc802c0802fdd000acc8084032974002208002ef909ff08684080026503a3988032099cac0048429944001e08065ff001988801c080011504a820808c08020e7012c88801e080011b043d9c80a0073a94013e01e870010e080016f6fc3cc801442e08c000a01d9e8001408001a5041f50801e085033f00017c80180807e5500020c8036080151708b7088060080222100d438801e080062b04f744809c4e62cc000c080025f03a54c8070088e24f00005480143488cc004037c7ac000e096c980070080118102890880440a466000280803a6700d170803e08041e70030f480240800dab00aec4805a0807dbd00bba8803a08001af0aee4c802c08002a10398bc8006,
  0x82c0570009e08006080658d00db7c805a0daba000400800bf5221ca08032080317f017bcc80040ae4ec001a0805dd7000380803c080c1190001288024082920f0002c0809c080cee300011880c6594824002a0800fe90a6658808e05528400a80290f40072038538022208023510732e481ce421cf8001a2b6c8400400801e71003d4480021e5bc0001e0800283007a74801002475c00545cd96c00b0019eec0118080003b0800067567da501f8080461300e9c482040c7e84002a0805c3901fce08014169e68001e080275f007bbc800cb06bc400540806fcd00f3bc8004bed2d4003e0a2388005a08195a100010c8006083798001808005a707ee18804006e748003801db5800640801b65000cf0802c08052c300080881440e057001661a13b403f6080002b1763b8801408013d9004f908022080013702cf1c801405e7d400baa0c870006c,
  0x307e30002404ba08003201e584002e08000f108003df0163c9019e100002935b554819e0800d0f7cfa70803c09e6b5100001880140854b170000d08018ac4c6002940800d21016ca880c076c41800900808a770034b88084867c70001608032cb002cf48074080146f19ec7480482b0e1c00700e0bd4003c08005ab01203c8002096180d000010802e0367a400180938ce500000c803c023184045604a1600030080059f044880801e1f989c001e0805903004ea880380b34c7900000880360804aef00caac803c0cf3ac001008016f700840c802408036590006e4850402ba640038197a8c001016b3cc000e080078d0d9fe8801e166864001208003350059c880d81677e8004234a9d40006080082702bb8880122bb464008e0800df353ffe8802a02067c00147ba8640016080098903d89080680801051003ec080347ef6a80014080042d00ff5080a8,
  0x7f3144005e1bb8f800c805c8b8000608007ed005944800608021f1015fe0815408000e3080010d2dbb09019a372c7400e40bb15400060ca61000100d1d300072074b140024080049d0084e4800c080017b0a05e480240c1d94001a08006f1419db0809c080022d06ee8880ee080064d12768c802008080f5011a44800a671e980030080008308000a32724a90056081027100576480040801d6303606c809c0800de70204fc803291cbc80088a8103802a008028c1000858811a3000003d38bec8062081c489001a50801008011fb09ee50817c65f9980024087b8710000d080580dda60006070e96000323202c400c041ad8402c808011a500863480020810f33000b38808a081164100108480060850b730000f8809a08007790218ac800c1b8f4c000e0803299004ca0800a08142750009848054080010d080015101cdad000205842000460800ce30039cc824813075c019c0f4524004e,
  0x71ca4060032330c015c0807aa50037ac805204fcc8004e0805a770025748066080121f008c408074080edbb0001188018081500b0000e8802e7928040050081876f0017fc804608001155989e0803e168c3400160e57e8003c0800b6f001f808038080013904669080180805179030b2080640800b2311f86880720801471001b3c800c0b7e94005a080078d05a9d8802a08026ad00b01c80f00800647040c148006087b00b0000d8800c08584cf0000f0806604170c0038080074500fe8480c0080268f03a82c8040080025f541b248018081a4dd0000fc801e33e778000e054e7400700800a1f07956c8024070c74001844624400421c7550002a1564ec004478885400280800f4d014c94829408010fd1e864c808c176b64001887c25c01260800fa70e0528826865d7380090911ef8001e0691bc003203d778000a0800c95002b8c803814c0d40078,
  0xb8c944004408064f10007ac802a0802f510067008022080159b02703c802a0802add019848806632fbd40002156308003c0800c31186b208036080c1490032cc800a911a60003c0e0838003624fda400021c6fb80028a73478001a0801db3029644801208ed8a7000010800a08b05c001e0801537006b408020080545f00f28080a29eaea4002e01dca0000c08003f5080046300a93900201467c80052144054039c080094d02082c82220ee668013e13ce8401869e43600032080500300056c8006080045500c23081ba084623b00030c800808002a102c62c800a080386500076880381310d8000408000a701bba0803808022030015708042080ac9d00015480220800d2b0014b88018080051588dec880144a8cf000181289200030405ec000786a1170002803ed0000688da990003009bbd00024080b3ed004ca881060800dd501d04c80bc,
  0x81cb710001d0800a080170900900c803008039bb0006cc802a08012af0104e88020061208004c024f90013e09942c0144080025708002f500767502d808018550361b4806408000c70236f4800201b410000c080150b0671f8804015ac08000209b7dc5000014802a804be0009c0825c4b000a488018083e75f0001a880f6066b2c01860692c0015008009250202a0800409b3e930000188018023fe80096173e44000c02d174002608000f107e9088042a3adec0052080109313c3b0803c0800ce3038928804881eec800060801da701e5348092298a68007c08103e500030080aa02396c00420804e91001a7884de05abf4000e6df8b002b80824ee90000a0800a08039a10068c4804e7258b000740806b950015f88022019d6400200859a4d00008c801206e4200018082204b000070801e0803c3500686c801c08003a10800853004b3d003c08014bd01b0e4804e08002810089288006,
  0xa5909300000880dc08000e310fb00803608003771a25e4871608001b7586bf880120855ddb0001cc8022080010d053a00804a05eef400420800b03b99758801c08007610039f0801e080ea2f000204800c1e5b8c004408017e1001a5c801c0e2eb400300222b4001408085e10014ec80be0623e8000c08005cf0f5280808c0800455006ec8801808799c70000388018d8a40800220819cc900110480260803d97001bf88082035dcc002c96a9dc00880803aeb000834802c35a75402040803d7302998c8594080007f06c004802808000590800151060f85002c08017c9021e9c800608008410026b08052ac61c40002099a58007608013bb0157d480140800293015ff4805208000e305a93080020802e9709089c80b48d50bc0028064f5c005a0d38000012083ec5300057c80320a0be23000008802808005571735f880129d6fd4006213e740003608006d91594cc8052725a30003c2cae880044,
  0x800047118e2480c009e07e700000c80d20c9210003823dc20003452726800da08153c50002a48018073174002408003d708006bb00628d00480807a1b0042f4814a0803cbf007828829269b154008c18691c008808005e70081fc80c85d1234000608011ab001b80842620f0ec002e08004810b0b38802408001010800209032671003663861c00383afcc4001cc7f224000808038d7000dfc800c0227d4000a08001bb74ba408008038ef0000a080d98100756c800c08190f300039c80981d96cc00940a4acb500000c81d6080006b095300810e12294400840cccc630000048004080144d025b6c802a08000e52ef6808002081489f0006bc80663bf530002808009e3010da0806897e1d0000a10f83c00f6080252700abf0801408001bb00ddc8801c057270001208058f90076d480120f6f48000c082060f0000f080840889231000048801a08057d3000fd480ac0806a3d0112ec80c2,
  0x17d4ec00240a82f5500000c800e0801147057e98801617055c0158230af401080805a8500343480ae08000df08007ed01b281021a08019cf000a14812609f3000078073dd001f808001074181a0828e08005d556319c801a07fbd00042115424004208037f701ca988034080570b02d2a080080810a8f000230803008000d30d91f080160800577155c34800e0803209012788803c080e6e300097080760801fd30182ac80260800cf10033b880784a91380034085d5b7000060803c08021b5149ce880200800de70017188046080018500be7480500801e13000c5c81b407874401440821aff00045c863016e0e4000e3d4330000c084c9fd00005880060ac88c001608001b70d9b00801a080e323002c3c80480c31cc00ae08f21d7000020807e51278c000a08002e31fe69080080801d39048140809a080008301f1c480140844b4001cd7f9c4000e080c88f0013f08004caff38001408001c93491e08016,
  0x85093500006080840807381002b68804429d91000480bbac0022e08002dd028f0c80a6d0f42801820805e310030bc804e08008c30228c8804243af24003c08000f10756bc8018b6963c0058c00954001e080037108008e9004ce100ea0801aad0132e4804e4e89100060080a2910001b080ea08106430000fc80560804bb30031f0801001a910003890fe2001bc0801c1916ac1880ae107f44000c08001df08001f30b35c500160800239017898801e305154003c0802969000d1480b0086661700012481ba07800001e8080263b0008f08280bbd0d00014063e18007826de48000c080008304ba0080400ec88000da082bb5500021480a60800755089e80801e08001b1041274800608000672367a8802408001cf080035900cb71009008009072a4410809c0800c8300124880e601b544000408001af0097bc80360800463269538801808163f1000138805033a1980012080015d080085100f80d001229b4c0000a,
  0x80ebed00010c80241596ac03eecb610003c847a11000720800dc70e08dc80460800167017a00803019b360000eb2aef4000608145cf001dd880640801b6b007cb08012a29bdc007208030b9000978802002fc6800760801d4109567c80780800cc7026d3c804e0801a4d0494d0800e084cbef00004c80060801433073a788094045720000208a2e5d0000dc8030080890b007e648022bdad88000c080460100d56080123f678c004241a1c8002c086da000dc08109d50001f8803c08003f56f2fd088361270ac000608041bd02a148801204b38c001e01d608000a749bd4002a1cfe3000300809d5b00147081b8050420005251390c000e07efa0000608106c9002d8c802808004a373116c800c081718b000bc480781432bc000c080d8a1001344800e7db8f800281dea280038080586f000958803a080933b00848480265ada980034,
  0x8006650276e08006080246b00a1bc804c08306cb000744803c0805cf901ece48026080017f27d2e88022080028d00d6bc802408100f1002bbc8056080041b009a00800608031670031248004082761d00009c80242c8134007a08545ed000070800a08471dd00023480140806dcf0036d4800a085fa0b0000608030080009d7a58008026080658f001b748006080d559000788804c08019db10eff080cc13bd380026b4b0bc00c60804d4100bae08120084a1830002608108082d69d0001708148031ec00140048bc0047408001a58787c8803c03f3e00082080005902ccf4801e50622000201353a0006a7f968c008c04193c001808246550007b4807007f2e4000e16ca68002e08005950f5364800e0800c0700571080b40800ffb3411e880400817245000b8880d2080139f002f4c80a20b6700002608003df0231d4806a0800305006960804208011f500c87c807e08007cf73b7208018080011508001a51736110012080048b00fa5c8074,
  0x801d9f00f120800601d514001808094450012b480380800e9b001394801208000df037ed080280c4d40001a080122b0045ac80d60aec6000ce08a7fc300001c802e01f038009c080253d040a1080d24d28e40008080136701690c8048080044302240c804e0800cf704c370802e47af0c010208009f71ba1d08110ac621004f0080175d0009908272451f9c000608000fbcd2d008018031d9000120843d6300052c8028080023301293c801a08030ef038968802808016c3002ec880020800cfb002e7c800c1c62bc0064080032b00bea4800c08410390000e480a84054140006189780000c074838003c0800355044610806ed2139c004e0801933000c68800c0339a000300800745022700808809bf700030b5b5100044233908007c08005c97d24d080360800905010b24801408536b100003480fc080020b0a463c852c082d17f000084822e049b3001d4a139e80044,
  0x27910004c080074f02aaf8804a056ccc0006d85ab8009a088f587000084824e07d81801ea08077ef013824801a08010af03958080403ac200001208000b3014874804404ed7c000c55ddc4002e085ca9d0002a08002baa0540058080914500036c802a080857b00a1b8808c03f34000520805eb7005a0c80380801655009e2c800c5414ec0052080092302db10800201e6dc01e4080289f00e2ec800207d6e0004e7d515c00a2c6c1400052050afc001470db94004c14421c011c29626400ba0822da5000170800c08001a306b558802a8676740066159188002e0c411c00140801efd0145dc80700bc07c0066022de80036084f63d00009c80b608002cf01513081fe12a53402320fbf7000320845d3900005c8016100000d08000356e400100d24b80dc009008013c337941c800c04c02c019a03ef300148,
  0x10630800660805d5b010eb480e0080022d6705ec805e0293a000480edf30002c082deef0001888018081520b000808800a0803f4104a85c805a08000ef151ec0802c02b4c800101678c80042080095f03bc1c8006080074b015a6880440ab85000a608050ef00194482d646318800c8080276d0c4568800c0918d0000c06941800126b7ba4003408005b3003984808c08007cd010544801c08018b3135ec484d008009230020d4806a0800b2300ff788018080009d08000e50257e9002c296e6000340800a9f9b20f8809808a1011000098803c53f8d000100803d210060308006256374005402421c0024080093543c1f4806011862c000e20e0a800dc08006790ce2e0802c06da9800f0080013772195880dc06a050000e080023301c274806a080064726a780803208014a1050624801008025ab005034801a08155dd000118800a55bf540020080038b061414817e022d8801f4,
  0x82320700019c80ba080023b1a6698803c08042730025d0822040479000e023ea300010080006d08000d341dbd1002408000e3011d78800c93a83000561437f4002e21af68008a181d64008c85f9f40010861264007a08002771013c8803ab79924002a080007108002810279c1001208001c902d864801a15b6f800360800eef007c0c803c2d9f0401120c8a60003c26aa0803628c21ec005e2874a801fa02979400280819fbb0016d48066c19788000e96a66c0012080204d0021b8800a080963d000684800208008e9005e0080100800805019320804e080002f08001a53da09500f20800611021f20811a0408ac00ee1c6290002002c9b0004808693c70000808100080002511b98082e8158310009220759c0090c75b5c001806220c002e0800c830080a0800e022db400420805d0b000940801e083a265000194805a8f1a7000f4,
  0x80601101441c800605c1280066080224f05d37c8136688f80004808f805300003080380812ca1002180803c081640f00281880dc07281000e608005f305921c806064f1fc01440aeae401f808111b3002284809c679cdc02d40800c5b00165c804808000fb08001cd07acf500aa08049550008f8804c08009e30a497080180705c0006008000974b7800802c080d06f0001588012080262705069c803c080235901e07480580800047a5b5a4809608029a1005eb0801203d614001e36507000f20800c731117dc800a080052fbb6908802a0800095026d9c814623a63803f608fe4a300004c803008000c7075cc4812608512ad000260807607f11c006606f9a8001208000a3080030501608d008a080011b0800755016e91002c04a0a800100802acd00b838804adbf314005e0805fc500bd18802a0808a0b0030fc8012c9aa10002a0804b59028a64805c0806cb301882c807e0801c4b000d2880060808ec70014bc802208024d706d3c880ce,
  0x32f45c000c080297500244c80d208f7f80010083256f0000788014d148e00052084aad100006c806207ef68000408001510902108014080b6a50007b880180812c770004b8805209f3e4000221097000160210540014d7810c001e10862000b808022b70f82b08098080035551fb80803a080061f003e348092085f1b9000058801c0855b67000030805a0800d03001f4480260808f690002308018080220f011c80800615638c0052080001308005771076710062083306100008c804608001b1d306808030083edd1000420803214dab40028047bd4005407926c003c16241400f6c812a00600080079f0065a0825212828c00720800fb313ae088002080611b00afcc80423cf91000700800095055770800208005ab00f0bc8030081b4af001564801208000c10800161133a09003a080335f00045c801a0800223023cc0c02e0800059466cd4801e080076d0191b8802008001df06d418800c03883000c6,
  0x8003fd013d3c80100808c99001734801408015bb01e76c808a02c468004c35a720003608324fd0000fc800e08254410001888010080576d00c7c88020080194902ac38806c03e560000c3efaf800b2d69d3401582072bc00340800137080092b00cfb5008c080010d013c34802808001c10800371022cbd015c0800f070068f4854e0ed8f0003008005ab0447708054080096b003268802e08000e5080037302e71d003e1361900070080676f014a908020080017b02a430807801fb2000640801471002898800e18fc640022067e7800786bffe8003c0800fbb00441080c80800a6f0ec740802a080003d44522c804003ed0c001a080009d22a1e8809a020b44001e0805449013a58800c080010f0101d0800e090c6f9000044803001a4f40016281178008002b148001e28a57c01320e02d801362d05c40498080204d0180b4806008032cf00e0c4826c080130700157c8034056cf40014,
  0x92691900000c805422398c000e0800d2d001598803a08001511972ec8018083fe510000cc8018080078d035c7c801804596c0008080759100067c803c0800679005fb4803a0a5318002c15cfe000b20f1464008008000e5080049d0110850126080047f5d9bf08226080299b083274802604c29802bc02d96001f201f0bc011a080049d010f6880840875db7000180801e02dd1400441c4c24000a11299800202147f80078080011b08004c7026a3900060f5c8400100742ec000828a6b400121fe2f80036270544000a082508d0002888044082278f000a3084120278dc010e080ddbf000d508014080de830043d880400800a3922d4d880140810ccd000200800c080a033007af8803c05e330000a0800481005ab48014081005d00161c8106094ab800120800b1b0137f4818802aa4c00e22f41b001e254658c003408008a5a7a2dc806e0807f13000788802a,
  0x815fd7000244803608038d70041808004080024b0ebae880320611e400220802d710233d0801a080be15005d04803608012df0044508016080009508003f501ad55005030ac24001214d8c000d808026f500dfd084a20320c4005608044db001ea08070080003d2a2f408030080062b008ca0801808b384b00003081dc080008b479c08800a080079d01073480020801aff01bd60800a0aacc4004e0806dcf00f870800e084046900004c80720846cf100013080a6cd929c000ecc686800540983e39000020800a0552b400c6080002908004eb087f010026b102e403120babb003601a7a9000f6795aac005e01e79800361767fc003c0b0c04003c256e54004e0933f0001201bdbc0042b1b3e80006080302904f8e48030162e4c0006084325f0003308044080005314627880101e8f8800480801a030333d8802608055c9005abc8034080b8f700297c804a137c90000a,
  0x808d9b009d508042106a4c00260827be3000ac0813808000a3080019101d2d10004026088005408000c701b960807805abd00030080007f080014b09a65100263748cc01560802b690052a8802801d44802de77bb1c00220f7d88001e0800551a1183480ea105258003008048ef00151880540812763001bf080384eef80027614e0c40012080abbb000670800aa581fc003c0926c4004208005b311b0e080740800595333cb880160e39c40048d8768c000e01c720000604a8cc002297bc90005008034370011f0803408006a32fdbb881ec06f2d0024e08020a10859f4809c45872c0016028d7000082d2360001008721d90000c0803c04a5f800900800e9b4ef91880fc081b9eb0013b081920b228400260802f5706c340801601b564000c08004fd1698fc804a38261800960800b89765574811e91f20001080f7b300002,
  0x86b7a300016c809c0802f0900d034803a02da98000c08002ab080037700a7d100020808d5b000d4c801c08018490c3c6c80260804a3900096880180ab1e800340809d610034b08038027b00000c53a7e8003a08da43b00003c80302a9294004ac4c580003408035c30008b88006080114501584c80260ccdc000060806c97010a24804208c8d47000050801808000977946008012c8dc04007e08078fb00caa0800c0800a970214a880660c109c009c3b5d5c002e08008e9009738800808036cd00105880281da468000c01c770000608049e50095c4803ea00aa800c61de3540018080110b32abec80ba08001c90c11d885766b035402a421f774001e02ca180060043d28004a08002950057ac802e5c8578009608020e30ce87480b66e9f800030a8bce0008e6c335400063ec7a800320800ab50146b4802e080cb650030d88050080a7570008f88004,
  0x8005ad9bcbc8805c08000ad0800377070a0101860802dc5002bcc8004080037101dae4800eaa42f0005207841400440812565000964801694a7d80024577a10001808001250849008006080026bb5f554817009d8ec0066082143700011884e412ac80002a5b7cac001a142aa8000c0828e0003a10cee40078080074504f524801e080010f1467c0822406b1f800524d1a5c001408009ef0b3bdc801208081af0023d8800a6738540036313278006c0807f630048308002a32d1c0046027ea0003c1e05e800120810e8b00030c803008006838768f4805608504050001e8801008137c500016880180801a4d0dc54880620800e1d1da0dc80280725f40002182350001e079e04007808156070006c4809c080b62f00ae7488b66c0fc0002c080357b0275f8809a01b3cc0006022ea8001e127be4005a080160f26e128803008000710997f88002,
  0x80024b01d2748014080172700308c80127fdab800600878215000038800a23298c002a45402001040800529015298830408006a3020310804216b51c001e04e150003208006f134f624806006675400580d880400980800c5b00787c80580804e0b03a3bc81927409b8002c064ca00042075f64003c080165502df1c808a6fac900010091470000252b6c4001802f054003a01dd1804200800d2d008628803edac3fc00300800b230c2c8c801ed8bf50000c1196a8001e072de400040804783000864801e0800b0300d8d8802c08020770fbc80805abf455c005e080020b1e8af0802a03449400560808d0100767080220800107017ae4802c1fcc1c005a2545c00088088416300015083e40800b5130a728802008027350017f8806a052b5400200802bf90016948102082a81500047080f0187730003c0c16180040,
  0x9caabc000608009ad0e2a90803008027c507cdf0802a080128f033f7c80340802ec1000b348030080795d00a974804e298ea8000e08010af01ddf48120084b5a100033482ec2d7fa4048e1f782800360802051012c74803c3cd90400220832e390000c0804e0805d47001a04801801ce540038ab7e9400045a2d0c012602b350008408127f70006188018094c395000018801a46193c00220b448000300887e6b000060803c162c78002ad2563400306657b4001475ac1c000608002650ebe4080c00820e19000140804e1476bc0018080047f019dcc806c0825771000c4480dc599b74017003ce54068a08010c9001570803484ccd80012080438d009dd48002089b147000020802e080cac900567c803608016971063f880240801bbf004650804808000c508002510ae3c1002a44bd04000608020c5008520806e080078d0060a4800c080098900232c80166bb7400096,
  0x8006ad68da3880423d8c6c000805faf40046080041b475ae880440801f7b00abe080160800097020f7c83da087a17300010082f20501b4001e0801d390829e0801408012291a62b8801e05b564000c1764dc002e27ab78006e75d1a4003a54cac800142b9370004202dfbc005e080013d0c735080de7f56fc00680804423016ad4809611445800c408001cf00f4b08044365168000a08a51c000cb06a6c001e028aa00062080026b1ce1f4810e6b464001f00817275001b608140080a98b0009a0800a0806e290016ec80060909c0002608aa2ff00009480640807ce501655480026af01800823b39f4003208000a308000c158c3c10004590f5800920243c4003a0804a7d002fa08338080191b00199081d2080035900d254807e082c22500015080121b300c000806944c002a77cd5800300801cb7000ed8807c0802b55004c5080aa,
  0xb1daf4003c76851c003208003f112a19880a6080006b080010114a0e5002408002e701af04807808011a507137c8014c55ea4004e080260f00fd30802a52ac74001e080002b0e3800801e5230dc009a0801eef00bc1081ca16c00c001e0ee1c000ac96c4c8001e0a5bf8f00000c800608001c10097e0803e08047fb003a2481f03ac314003e02118800340801c3d0016e080080802cb7035110800410a4a800382b6ad8009a0a5774001ea3dda8003008027ef020bf8802608006ad1e01f480823d7a48001e05411400a208009ad005c888170080033d02dc58812092f4b8048c08002ef3bde80800a08027d101182c801208000530502f8803009316800140806e7500b6c08006080e6e900023c8096081bea7001ca881d208005bf20a8dc80aa0807d59008b108058080669b001aa0806801ea10002a1a27e40018109394001008171770021cc8030080883d00b2448042,
  0x5e53d0006401975800181a85a8008c08000df080014b027501002208015292f4954803e43e2c000700801aad017ee080120232bc01620802b97009e58802c0212e001ba200000547f6948098030a1c001208000b513224880160801a21091944801e081e77f0002108048080142f002ca080c80800655013850832e080c5c30004bc816a08014750096a08022080320900b5bc802c083be0d00004c801e090ef4f000038800c0800fbb3e66b081625cdc7400360800139080016101a081000411c2c800783989e80024080d5310006c08014637a0800040828f0001a080d50b00127c800a08049030323b8803218d82c0052080d8110012c0802a02a09c0170776bcc01060804e95007980807e0409bc019a080170f04f55080a035cf7000c808e7800016082172700021c80140800f2900233c8046080014b127aa0801808002ef03e4f0804a0fbd140088080170900717c81b801d1c402d4,
  0x2a6bf8007c08000fb317280801a0cb106100000480283d7bd4000c08012471cb3e4800c0b730c00241b5eec0068086ccb300007c803a82a6400098080009701f430803a0800b7b5635ec80f008000c717dc0c809e0801fff034880810608001a300882c80ae0801b7f01d20883c60532140108025794019e080958f00084081623c9b04008008004930cdc6c800c056494000c0804fa90063dc801e0800b9922c570801806362000600e9860006a0d578c000c084a7d70003b4800c08001c96917f4c05008051470021ec802213a32800320c915f3000004800615c838003a6e3cf400242f51f400560201a0000604e05c00e4ceafbc01e00c21ec0226025c80026608032b30012bc824608005775626e8809a0943ff300000c803e080021d080037100f899001608044d700042c80300df5fc004e03e010000218b29400120804483008398800c,
  0x800d8d00b370801a08024410021f4805e08001c108003f100a98100380800d4f5d1af08018083b5430001a080488b9610003a7f47e4005a08001010860e88006080325d00147c803809bf140022080e75500664880ba0a2bac002a08029c300afe0803008002ef2b05c0811008046e50004a080c408093d700079881280804e0b005ba8819608001010204cc806c08014a108915480b00cd024007c0937a403ba041a1800080b1b48007c0801b730011708012080d0130002f4805608003771dba60802ed30d0400ba1387b0000e0801337349514800409e61c0014375ed4002a08000b5021bb08040080005308000611017f10074080d4590037288028083ce80008086d553000068805405c9c002ee0821ab700084481ec0800083080030504bc7500f66357e0000a1012ec0002080121d002528802806a1e8005c080769f00a900800a080052900c5348042088fc0b0000788002081495d002804808242dc200074,
  0x4ccf680012080014b01356c807a020020003c32dfb8000a080259d0011c4809c5d1e0c003e0800d551b7ca0815a16fee4002a0801ca50209b8800c08007517ec900801208175f900056480080802d3b00160c80b808293a5000084816e06af8003545fd40802843500f000e40ee748000a081de510002ac801e03811800bc151e40002233f2c400060800419080bb080140801bd903c898805a08009fd00c0948036083907f0005088012084f34f00003480c008002e719a14c803a18d230000c08003cb025c68809208011a70c3ab4805e635238001e367494005a080022d33c168809c080050bd856d080024396cc047408370c700079c82d60a39cff000008804008547210000488062081806b000104802216cb300030080473501da308006220adc003c01bb9400d29ac0380054080e97b000ea0807a073b34001e849eb0001c0805e27002b088024,
  0x2774dc0002420f20007008032b300b280804217f46c00324126e8002a0a8cd4004c080064d009e64802a0800949245ec8801e080009d408b348020081a17d000094801e1673600048025750008a2f525c004804ceac0306912d60054008000a704e86080122e6f6c00a80802665000f348022080078d060558804e0801faf00189c800e080017b009d1080063b976400de798e180016080052f14604c8012a2f708006e08004ff37232c802e2fbda0001e08006cd5de214801a9ea8f000420f4b14000a521688003c0cc420003cb164f8002a080275309ed0c802a0801ef7033780802408027950017e880b408003b300c2108020080398b00793085320b10b400a839501c003008018eb00885c80320800db70017d8828e080006d17a1ac801208000bf08000e5079109001e08082f1002bfc801e08003d19fcd60806408024fb06e988805a04284c0036,
  0x3800002080005978f7a14030039d6000280802ff502dd5080320cf17c0024362d8c001e08000830e5dd8809001ff58004608001f708006c5009f6d001e080109100a080803e0311fc001c0d296c00025d9548000608026ef010504803c7486dc006608002dd0619a8801c2d6cc0002a0801b3705f574800c081bbb70007a48062027a30000c085d4790000f8803c0836a57000380806c08011c30d5a28801c08008270066308008080b9a10001608052031344003c08005cb55a33480200812ff50007cc80120317e00288093aa1d000010808e0800acf00e4fc80f803b9b401740f349400ac06a16400420804807000900836605601c005a0836379000180800c0800425007d28800e0fc2b400120800fa700bf38802aad59c40022287d30001a083db5f00028c80b2080271906e268801275d3d4014c07a75c00a20800a63063d1881fc08019fd00090080480437700006,
  0x99b9dc00de08000656d8ba0803208f384d00002c8030080585b023534804e0274c0000a020ea4002a08243bb0000a88030080044301420880200801a7d0584d880302b293800700800185071a18805c080166d0a4bc0806a0808321000294805c0800737005c54814a6bafa0018608013d5001b2c854608059bd00032880a22a577c00760800067051468802a08074e701aeec802c0803f590007dc80220391c8000c080034763ab30801a0800139012d54802237a598004ed31004001214f6b800305059c800660801f0d095664804408001c1012614800612ab6800220800b2d00a044809201d1b00010080745d0031b0805a0812d9100012c80020803cdd005a088028087ddfb000048802a148dac027c080280701190480187f458c001e1ae170001408077350003f8804208021af00bc5c81cc08006230b043c855e0811525001230804a10b0c4003c061ebc00160803eef00afc8802c,
  0x8b7acc0012cf76f8001408013671e2fe0820208002cf069edc83de08000430c5be082f6abf914001c041f940060080c149001d7c801e081c0e1000540800e53d37c002e055ab8003018ab48001201edd400720808f59009960800808005a7009cb08030081be87001e508018080102b0091c0807808021f10491308046080474b0187bc8008100001d1188dc805a24ac000024082501b00042880420802ce10068a4802e080135d3489d880540ca0b000440800bb70021b880789787e80028099fa800ce08044ab0005cc803c0812ce500013c800c0808db5000a3c803c080009d03855480280a8a5c012208000491216f082084ad8a0010411f28805980800449004e18800c080087148f330803608503bd00017480901203240038083365b0001348004080c88100036c801a08011d1001358800a2b3bcc000c028cbc000e34723000040815ddf0000a880200809b2f0003e88016,
  0xc5fc64001a8def08000608016450092cc80760800ddb0033c0802c02a818002a550bdc009a3164a0001407cd4801380825a83000c5880180b22a65000008804003c948004a02a3ac001008053db0004d4806008034bb03e7fc806c14b2e4028a07a85800060800359057374809a081c9af00031881640801db702f2d08262080269f077094826c6d6ebc002a29f2c0000a08000fb2737ec801e03def0004a0800bfb07b51480280866ef500018c804a080f0d9000368800a08016eb1528d4800e080edd7002f38800c081152d0004d08076894444005a1180b0005c08002cf014fa8802207f1f4002c0801b2301643c800a3bc7d800301a632800020800c890044a4801e0800989574a48804c08003ad036b10803c0814017000588801e09a7b3500000c806008000f1c34e6c80800800623d5def4806c08005ab00517c800c64a9a4001e08028d5002d108028089700008a,
  0x9554fb000024804208001bb30adb8806e080008301eadc807608003594f0860802a0fa35c00080aeebc005e080078b76350080a80822f4900069080c229701c014e0b3af0007e08005f30066cc800e080004745b468802a03765400ae0c75f800580800b572601a88120080002908000b50bdb29024e080c2a7000ab480b24174f801c2080042d00bb5c81f808001a503855c805a0800e5d001350801208033ad0048e4803008019ab0d76dc804a0800bf5004c288034080001f2d76b08026087ef7f00004c805205b1400038080f4af00037080120be5c4004210000c106f488804608043070006b480962516d000a40809a8b00017880100ff2b80014080421f000b20809008000c75011c0801e080bc2300358c806010e494005a0807e4100fb5081002908b00134080013902cc3884d2417024003249bee0002408002ef0128d8801e08005ad00a27480528856a8003c0384000078049e300012,
  0x15387c002004e7f400040800d2b003b348018080085901ad8480d401e72400a630039000b6088b62700001c812c16a1a4002408008e95bfb7480660800851003a48808a04196c019e080008908002950cb48903cc4e64f00010082ca530000f0800e245df4000a5dd56000300819061000e4080060805b970005f480320242f0007c0802773024b28801a0277fc00e208392090000608042080002b0ee674806203d43800040824f850010b0801421f6f8001c214530000209a5f4004c15b73c00380800265080052700e8cd027402181c01e872eb24008208b7b800300800b930458b8801e0800a85122c34805a381528000c0800233c064808062033b9c004008add73000024803e01ccc001301b3f6001fa2950ac00c4080393d047e14803c08032c9001d4c803e080021d1a839080d823dec000340813dcf000168800225fbc40034,
  0x80083303fb9880364ba42c002405eb7c00400813e01000f6c80020ce900004008005c9014e80800e080637d00fe3c804c41b7dc004e08af30007a0801aff006c7480b40819903002464801c080035b00cce486ea081ba510001388020080099b0136d88010080159700502880261059a400820943b7300001880d20d512c01323da97000680814783000f408016080073703bfc480029ba6d000126c9a1c002802574c001e19dca0003202b82c00c008198910003f48006837010003c080153d000e18800a0803bf50104ac8176082ecb50000f880060258f4000c09be24003649aa3800100d3248002c0807a5f001ed080540805bc90004a8813646c3a403de40d460019e083700900015c8026b8049800280801d1b0052f88078c623e8000e080f04700164c804c0800d874dce5c800c03f7a400080801dd707a1d4806404c5cc000c,
  0x6f2f340002c2bbb0009608035e700074c80160802e370156788006080013d080026b02bb9d004408009e3002444800608035bf0009288054027cd000660803607001a5480042209bc0012080e933003a68817c0401c0001e0801237000df4800c23d7ac00460800e75018ae08012426f5400de08000e306a3808254080b32700a25880b828609800ce42c23c0106080d03d001ec082c40801a171fccc880fc5e3140006c084204700016880020800773172a0c80120804061046b408012080003b07684c8042586c480100057cd8002079b9380064560fd000b6277cf40006080611b000a78800c15ec000034362778003804a3f8001c13251001ecb3a2b8036808000c501919881329f7f0c001608029870166988048080038f0120d8806007123800b0019d18008a08029ed01352c803405c9940006036d80004e08007f750e9448056,
  0x72141c0020080587300815c805e081675d0000a88042be07f400120804fdb003f0080200837709000040802808006a10131708012150dbc00a20c01380018490b18002c01fa80000c080114700d9488096082e96d0003dc803c03374c00a004f5b400b00272cc00940da6f402820800035171a388050080067f003b38803a31ef6c020c080624b002bc48292080121d002e688020085a95500015880300806ccb0085488096beb69400c64499b000227346c4003c06cc84002a0801b830090c080180800d8b23d4508060126db00042080a6c100a5b48026098180000a56d444007a0806f4d0075f88046080063d1afacc803208008ef0048f880180807063006f8880120363f400a80802159000ab48276080016710e2088148674fb8007a0800397017ee48064080011b08b59c803c02655c00301c36ec008c080062f00dcac83b80a57bc003c,
  0x8019990028d480143299b4000614dd60003c083bf5700005880120816e05002254804808074b7001c4c8028080005303c2c4801e02d768009008002f9007b1887aa4a741402a2050a1000240810499000578800a0210fc002c0652f400100800281023c94800c01c014000208000472abec0802208000c51398e4801a0800223112288800a080249b048d2c80420d1010005ca3aee8003001a248000a0827e0900030c800c52fd7c005ad29be8003c083b251000540802a0806d0f00063c80260446e0005a1f20440058080184300d32c803208011630014c8808408000539422b080ee511224018ebcac8804ce080041b05de14801e055d000028080c277000b108048082c23d0001e0800c20ca78005c0800259057550800a3f9fcc00740a08b19000014803620b55800963d8014003c023174001c0829ebb000114800806a7fc00ac,
  0x80012501a544804201a6d000660749ac055a101ef001cc0809ebd002088801a02ee94003c0818e63001084803c080828500a03480100800a7b19da54804e080bf390001f8807e080058139405c802a0e2338000c5a6ed000c608002a502711480021614a0014a08d83df00002c8010080074f03009c800608001f7007fe08024608cb800323cedbc00780801a6900373c801c0805aa901a3ac8038080c25d0094dc800416f32c002402a714002c080040f0e605c803c080aeb900083c817408002cf08002e300599d064c080006b08000f112f3fd006e08005030108a0805a08005e706279480760800095018d80808c032b1800b82402b800120802b3d00087c800c28f5e4001e0802ba900e580802408011450f0078800808069b300653880400a29480006274c5c00480a48bc003c0868bc0002080402b00d0d080121b029c0096080067900f8c0803a080bd7100078c8006081399f0000c08036,
  0x3438000020803d6f00acdc80640800e7d00867c800608095f90005288012080387100f354803608216230000a88020080156700602880460800f470335dc8006080085d0030c080144ee968003c0800b1503aa20800a08004cd021264801e08027b902c010800c08001510eede8807a940e04003a7c2b7000d233b58c0014689f2400660800e570f7ac8801c0800335099000805a080096b0acb6c807a0e43c80006036e5c081024fc8c007e0800d870019f0804010edb0000608401a700003c8020540f34001c080002908000470f7a1d00b66056c0002813d0700038080076d004a00800402797800440800199850070807c08055e700d668801e5a3864000e080972b0010a0809a080150b02d4d4801e0f8a90004208004194569fc801e0958b0001e080006d080010766738d001a080c5c30003808028080146b00207080449daea8004205c00c00240ec8b400222028780042,
  0x801c271be7548078056ba40036080007f086ac080140816c87000b7880100800d81005c288006cea114000e0802ed30035b0801034f230025e080059f0051cc81220800265011e90803a125e7400540a0fbc000808002a1008d2c80120b7ce0004c08003550091f8810a0898e3f0000dc8256104598019a21635c01cc08215d1000a74805001a9cc0018c06ab4000a0801efd001b18800808001190a0d98800c080266f004090804608035d5000ef4800601f968005008000671b4aa8801e543484006a0643f8026008010fd033058802e081190b001d94804a8b4ff8003a08008290022ec800c03749400263fb92000284be5b00002080015108001d300e6d5003c082159f000074801608004c7040818804e03137401380800301004d3480aaacdf08003a05a09c00bc098d093000014810e100000d5a8480867e050504000c0812d6f002834801c1e10bc005a,
  0xdce48001848f858000231d59c0012a4fa20001008000c729d840806033768000564eff34003c28db4c0022c0a3980024088f78b0000f080c615c414007e094d47500001880541d5320005c0800e2f009448809608ce2b50000148012080477101a188803c081b60019e23ab8c034608242e1000078800e08019db0fa8f4800408013eb00309c804a0800b656e04e08268b9481000180800607003960c00609cc6d500000c80841365b4015c080364d009d5c800c080018d022f748044084eeb30001c480645b8b0400507ab814000408020ef0ade2c806c1ca55c00863ba3a0001c08012b5050c8880260808dc50003d4801c2e06a4009801a824001e080015d5129f880b412c73001fe08005110036ec823e0802fcf028f3880a413b7700006080156b000c6482341fe14c018c0800b0300e44480d201d260001008000b30632408012,
  0x3b2f78013c3d0e00006606b8a40026087b7db000028816008004a902158882363fb53402d60800a1f042a7081c202ad6c007e0800a97006590801c144b58002a08f5a5b00003c800c062244005608180670004c0802808001190800335028fb1005008db0f500007080106f3690001208004630494c4803e080074f003fb0804e08013f927738480422c0e100010122fd000a808000951f32008078081470700075080122c2dc4000808046e5000c6480100af254004e08021e903c72080420831ac500027c801e50e620009655fe3c00146a5a3400181af854001e081d50f0003a080be080cd810028ec80a2080023b010aa0810e080011993c95480cc08002ab0aa93480c211a088002a08031d500050c8010cc135c000c080014b080033b00aecd006c080083f009b64802a080ed590021f0810a02555c003c08002ef2035848004426114052a082aa5100014880941e7f200114,
  0x6ffec000885c21d000900800eed096ab081620805cd10008dc860e09bdf7f000010802408029210019e8800c08473f5000190803408000f104afb8802a080101f00555c814a084fbd1000180800808041930004d0801001bff0000203037c002a080026b00fb788052028464006003fad40072080046302cfd080322a806c0064019c8c001443ac14000608009593ad3b08058080001f080006d1d7061000208b3f6900006480120c0e08006008002e74235988040a9edc800860822c75000eb4800a03679800a2080276b0c84fc80bc53e1540024b369cc01ec0800e27003a34856e0800d2b7328a0806e01c8a400040803c5b027fe4802c587f5c00280f009c006e04c68800040800c7716e7b0802008415db00029080040841c8008c08007270051d0804c23431800240808e79011a30801460fec8003408019b1000f6080120801357004efc8098030044002a,
  0x3fda000de08007f70023b480940a5a77f00000c800e9e22a0005284831c006c08023ef01b894810a0803eb90051b08028080663b0031808098080698300db10801cad7be8000c034800004a07933c008a2bd498004208020470012f480400800e4b1692cc8092095811300001080160800089186474803c08146030008ac809043647c003c08011690046d4806e080786d00870880100bb96800180305b80074080a6ff004ba081080f851002580801b2f031d2084a408060790042088070177048011c08008e9011140800a08002d700c66c802ad1dcd800320eb744005e080083f0040088078080024b020928804226b164000c23ad8c000c4b903c000e0805623008c18802a080ca9300049c801e1964c8003a0800de7016d7c8086022c480028080035f0044888006080201d0161f4802a08100b70006188054a9abb00036080814000c3ac9740026,
  0x6f070c00128327b000540806a370006888042080188f01a9bc802431ec94005a08007e101ccb8800a09ae6c00128a6ff0007e0800083080008b042e35003805da2400221877a0007209590400b608004cf0caf90805808004259ea7e080080806d2700edd0806601fa3c011a552410002204ebf4005a6834a8000282198c014a0800985220600808e5a90fc01aa08034e1025890846e05d90c01be1f08e80034081ad05000690800e7284c400044ca31c00840800133080026500f30d0050080026b14c8b480041c41240050080f18d00019c800603c1900054081170d000128802219005c003808009fd15d99c805a061c4000100800e950100e0803c08020890136c8803294c03c0142157a40008408cec5f000048815e0ec8fc00cc0800f5b0026e4811831dff400aa080019108001eb00a76102581a24b000e206b34c0086,
  0x800727079e0c80380800f4d13e0ac80660576b80030028c580016083ddb70004d4803e748490003a02c9c4004e08179e100078080de01e864001a058bd000100d5f30001808101a5000540804a11fb1c00426a75d800103f700800440800c612fcf80805208004a3020acc802c79eea400180805a85010fdc802a080021d00e3008562081c231000aec813208005936fa5a8825e34dde4007e08000a7961860800808016b501f9308016085ba9900003c800e01b178004608034af000c0c80060800935064d7080143edde800180801f0d0030c88012087682f00011c8028080045500c9fc800211b9600030036e00001e080348100497c802e0d3e18001a08051c100086c80f0081ef770000ac804602941800120801f9700072c806c6da13c006e232df000283b4a20032a2c77d404c408007d303abc4801e0806c670007a8804608137110001a48014,
  0x13660c0196080b7cb0003c080c608004c7003294822808001a3080024b01476d00120f66c0000e0801dd701ffc4804c08000b308000f11af19d00200804207001e8c8076061e6000740fc3f800601185c8002a08917590000bc807e09fd2800c003707801ea08003df4690ec8062132d300010307dd0000e436abc0072080032905d1d0802808018e5255420800808016d9029ef080540c44d8002e08047c3000ec4819a325a7801c008029bf018d38800601d814005008d31a700002c805408003c706e7a4800a08002874d3e50802a080d49500021c80261f43b0001001fbf0006e08029110240448100389e740170a6a07400180e45b40046083963d000048801e0803a4b0009e48026080f6eb000f5083b808002230a020080f854dfd00292bb580400060ab66000c2080011509d49c802e08002a108a300801408038dd0071a8800608001d3013aec8016148c200066,
  0x8000950839948026023b58001c398dc0000e07aac400301aa7b4005802484c0014989fcc0036080143b00440080180801c4500c25085100f0df00226080834d00072c81166f8e18000a080faab0002ac806608002dd00baa880420800c9d004ac48020080fd7b000194800c082fa05000134802e8831a00008080050b23f4508072541f9c00122b4e18008e58545c00420809ab7003708801ab2e05c0064621b1c0042021f48000c0800fd906e5b0807e0801c130673ec80200853e6d00008c800a7195800078168e10001e050c1c004a08000fb104bc0802e08002410077c4802a08015b5000e7080420803215006594801e08001af0092d08060081fdd500039080189a77600092085f9403c40802d7104c77c803e04c798001808156a900015880240802267001540800a03546c00184e9eac000e0811ecd000f2080360800bfb9f5af48084,
  0x8000b5014560802e08003015707d481e001bd5c013208001eb7aa36083f20812bed0001ac809002ec9400220832315000318801a0fc8a4002a08038530043d0800408007cd5f40a8801408410ab0003a0803a08019db001f4480b4b6ee9c00060800a310017288018080073713b318803c080075703ebb080120800d036fffcc80c808000ad0521fc81682e36dc0040080026b0868d4802c080955d0001ac801e82e83800280808c3b0065e8800ec0ee1c0042080028739d9a8803c0800b5d6c2330809a0802531000b3480620c7a3802d40eb6b0003623234400c8080018549c114803c6da3fc006425abbc0018ad4204001208231d7000960808608059e301b254800a11388000aa082d14b00020c807c080008905856c816208012310028b080f00eebf001b008009e3020bb0802c021878015a2ff0f4001208000bf08006df021001005c1125f800420bfcfc00364ec5a8000a,
  0x2fb6401c8081165f0042d481ea08009f507077082ca5fcd0c01d49f1adc00324bebf000303baeb0002802112000b0085bb5b00020080460801271047a84801a3d2d4000ae08059bd0092248064104c4c0008daa0f4002e086250005602b064001c0a0eb400060fe040001408140650000e88016035afc00aa08008e10087c8811808001a50470b882fc2ec4f0007814510003d808103f9000170800606d33c001c0754740048cf7854002c5de7dc00825c53200006080031d010164806208068ed001190811408035dd0015c8804608bf85700002480420800fd300fa38800e080084101cfc48010080500301421480060b559000b60667fc002a08031c700ed5080100800c3118dcb0801e13b834000e08002f9b97a18802209b9640042080038f00ce70800818e440003a15bf9400a20288180014,
  0x46710001808001b700a0e0804401a97800641f3a10004808007bb3ed180802a2fa1a40006080002b080003526d36100020801dc50020548070080279b0c51b4804a0801613058858800c0c4bd0002a1e2644003a0a3818001e080229d002a6c802c0813f27000ff480a00243b4002408000130c6ffc80123cba4800f208002cfc7a54c850e08004ff003768825408005bf4313e0800a08706bd00003c802a08029ed030d0880800802ba3002a08801c0801f0d000cc08002080021d00b84c80281bcf24003c100be400200812f970000ec800a228f60006e5334740070069c24001e36556800241fb8a0001e07515c0098080a76b00038c80b2080399b02d690805408001d30148f8802656992c000a0289f8005c0816c61002a1080180808ef70003e08078119ed0007294644400100cb01c009608048ef000c00802c080c1330008d880f60e83e40054,
  0x837fc9000760802e03951c005a080004908002cf177c3100a4084c5070000b880120800c7300122c8052080802300084080140801ad50bfdf8801c08000fb281e20802401cb48001a0803611000b848078083fccb0001ac807e1afd88002a81fe24046808067370004c4807094950c013e0ace18004a08005ab68b2c48036501548000c08025310f1720803a080b1310009b4800c08016690150548030080d56700035480060800779173f28803005b9380024698f40002c0856d8b00003880d008e0080012080110506fbac80860800b3f054e78803015eac80396197a7c0018169b64001608000f108001cf070f5100b41b9828000e6954d400f008009771eea7c82280fe16402a00800b516f2ecc802403bf8c0004080aa83006d14801e4f6cb0000651fce4002a0801369357690803634b93c005408060790003e4800208004fd00309880400800b151e5e088008026de8004c,
  0x765e4005608436cd0000388030080152b0075c8801c08003fd0277e08008080810d0005b08006261ddc0030736e5c007008058bd0169bc8422080788300cac08070080327b0006608314019838005808003b31c91e8806e0804d6501acfc804e220ed000400756300006032b1401dc0cc520f000004805e828870007a06f11c000c0807a150038e480060dd468002a07e5a4006413aed4001e06ac2000500800b23145000800a0862d2500003c802c07a2dc013608010b1006a0880800802c5905fd2880b40803bad001fc0810038e5c0003c0883cfb000138805006bab80024bf4b200088080683b005af0803e4932ec0096041308034e0808c53001c7c801601c3e000ae0802a6b00309c8006066fa8001210afdc0036080ba79000a38818e08107b700015480dc04185c023c0800515615664801c62145c00a208040b10004e08020,
  0x8ff0d900003880acb9d1e0001808009ef018870801e185694018808000a3c0d51485c20c6c60012c2283d8001243a484000c080358f0605348014080042d00da54801207ae00001c533478002a0818ba70001bc80083ef4a401060801ec50059e880ec08006d901c180812404a538000e0822921000d9c800408024df006fe4800e08005ad080083f003b4900280246480006081862500072c801405841400480801d230280dc802a61a39000480803a5102a70080640831c790004c88194080089b04615080a02342d0000e0c9fdc033a080098f026f4084080801dc5071250804a804194000608029bf02f7b0801e08834c0034787b9c005a0801a1107a2c8800808002c5006c9880221281b4004e9056e8009608034a50086ac800808004d500b504802808002f9080042d00b4b5002008003b9029e3480163441f000145e87b800460ded44007408042dd019fdc8148,
  0xcec66000160800119080041b00e3c50042080137b3022b08018080246b02a900801ebf558400260897e35000028800a054d44000c0aa634000c08191cb0001448042080835d002850802a08000c104a10c80140800acf0216348042040ff00042920794000a0819ab70000d8800624f39c003c080f38b00639c80482c9f7c00600801e1316eef48090080260f0af5e480e678a868001ed2cc34003c175834003a08014750edd50801208264e300089480f69afe600210056a000002089118700011c80ee080016108002b3030ae1015c080cc1d000348838608008ef003ddc8034080026b00815480180800fe900db3c805608000c7080013d475a49004201fc34004605eb78004e67ade4006e080020b080045d007251008e08010251b5c4c806e08029ab03eff8805408103bb000130802401f2e8009410a280002a7ee3ac000802248c000608002bd009110805a01c88c0004084e0c10000fc800e,
  0xdb2b000420c677c002208d740500001880a2080030502a8dc8030080003b080024105385d006608010c10027d880480805c6f0002e8804e08020ef07128c800e09772e1000010801c2c0e08000c028a40004408000a703d31880100e8188010a27427c00b83b232c00fc17ef4406ea080095f0c3348806608001a308edc480080a6cac00820801feb025f0880c60800821c67944801e228960005c0806c350009388030300008001808024170252c8807e080047f00755c8018080b5ab00110c8048080a65d00041c8024673004002a32948000340800f430369188032080022d054fac803c11a7b400040801d21002b74803e08379190002f88004372930001a0800a8500b4dc80400a15ce300000c806008001df1919dc80300800d4f03402c800608002f504d610809e080332b00515c805a0806f610003e0803008240a100028080b4085ccf3000028802a0800abd0579c4822e08187c90001188252080ac1b001d5c84f2,
  0x800d0f0be414803a08057ef001830800879b5800040b71800006c1d8578004e0fdd7c00268bfe4000280800097080035502c07100a2081dc5d000c6c820c239adc007c08122ab0000e4800299f7280046080403f02c4fc802008015c109fa1c802893c33c02d8b4391c01a2080ed950007c8801e08002a100c7d4800e181d90005255cd4c0008021c440016cf2a300054308e08003e08003b9c27a7c804e080ae4f001030802e0804d8300b2bc80180d7cdc00480803c1f000b04809808018e500254c80ba080800f0175f0802a338c5400fc04550c00469b51e8008c0a4b6000a001fda000fc08431630004c884a6080211300ed3483120b60f8002a0bc6e400123f91c0003a0810b550001ec809c0a7124003808041e7004cf4800c1035f4000a080033d4c7dd880420811f63000144800208256ab00037080280810f7b0001e08008,
  0x80ba25000244802a0816d71001550805a0df84407a4080002b080009d06a3ad00960800737352888800c0703f0000c080068304c118802854e358004e08003550800509006f5500c604482000200bf720002a74e2040016046920004e423174000608173c9000228801e080784005c080025902eff4800a07f530006c080045d133cc880200800b93007aa8805e10000c702eee4801866030c0020080079f06331c800a0803fbf033d3880c00349c800de5fee2400da08016d9045db8808a0498a400280ba504001e07f008006c0801b310787b0815e08099c70002cc8090080cb1700013c80880567e4003608812210000488062080d4630029548004080069d06e1b4800632fa000012080115f081d7480c00e9fac000e080637d0004c08024048f08005806e478014401e9c0006c022998019408012b9001340801e05cf5400ba0495700306,
  0x80872f0006e4802a08000a71a2b0081e00831cd50006c084a00826dcb0004008006a08c44007e08004d502e978810208011a7490d9c8034080456100dc8c800e03bb90002801ec60003008026050114c08002071b540004076e5400180879bd300009c80200806751001b148018235c4c00160c361800c20a817c0030a8ac6c001e080637f0037b8800c0801b250042d0801208491c0046059400007a019cf400a003090c07da08018350029e880180807807019608801a081623500142c804208cf5000541e91580004080375d00a9808032172e7c000c0c0ecc00482713cc001e0800923005a58803008a6cf90000288028d3f8d800300224b8002402f9a000260806571010dd480600800dbd005e0480540578ec00fa0836bc50000d880500b4d975000008801c08000c50a59608012a22784001e080110b14a9008038090cb00006,
  0x8010c90019a48078080040f0175bc802c0814ecf0028fc80160804cf302ebd880304518d80020080092b006c888022081a6d700054c80a208016b5002c10804e082e64f00024c80360803aa900040880080800e75013268802a0800745007cf48028546684000c19e93c0078080975b0001d480c608018711219e0803e08f104001808005d50077fc804808001510288d480a8081e8bf00063480540235c402a0aa306c04d80800da306bc34800e08001bb02d4a080420800f3164e79c806042593c00481d9d5c00343f91a4000e15adc8000407194000060800c91043d7c803c4b19a400c2038c7800340802b6f0b93d0803c0804ab10026b8801e0ca62c00381e625c00fa0800049ba8808809e0504ac0006080fa130012508004082748b0000a8804208a4d73000024804201d6a000d2425a54005460056400540a0194005c05cddc00660800dc901a5e8800a,
  0x8230d50002688004224730000e080e2ab005edc801e073a98000c086e400010080425b016620801443c0d8003a0cbb44002008ddde3000014802204b4800008181db0003a826824006609dd10028808000e508001671f39210144080038b0d7478802c060640001e082c671000094800c363d3c0030080e449000394800a816dc8000608007e186391c804a3daed8000a08003ad080069d0054cd001e080261500e118800202e144009008001b7019a748078082107300016c809604671800ea081e8b90009ac810e63ad48016c23fb800050649360005a08de440010081c9c700024c802c08163070004ac804e08000b308000f162bee9000a0871f2d00003c805c08063c1000bb4800c691a14005804f734002a0836f370004508008052060006a080012533d19481b267f678002a080a37b000ae4814a0800067080008b02c90103e205a26400241059fc0054,
  0x8009593466c8809608000fb080010d2d2b15001a0c4888079e0800529004394800a08040430065b8801e0908ab700003c802a080022312361880020394b4000a080015b014d60800608000890800133057d15003023b9ec00aab33360002e3dff7400600800277237864802a08079af002130801a019ea400065e6e70000a0801a93013a64804e080011900d5008042082b9250001bc8066055f5000185dc180006c63b088001e140b44000607d8e0002408003cb58cd5880082c6a38002e084d5eb000354800211de38000c3c9590002ec793140036080416b0021a8802664ed1c002801c41c005a0800b23ab01f8802c080f42b0003e0802e08000df080013d04806d003c1d865c0072080335b0158288012096306f00000c804e08029050009d8803c08a93003901fcd1004b01ac5b0008a08000b50191f4800208220850000988042080235900769481561812f80018,
  0x128ce40042080210d008500800c080f871001478800c08053ef0300d0804e0be85c0022080016f1d901080ea019ecc01e21edef80082080159102072480de08061cd002958812c0800bb902f040801a0801273000ca4800608018e5000d0080060800e9b002bfc8112551010000608000d30133bc80320e2d60000408008270266e8809608beb4004e08096a9009090804203648c000e0800043da3710805a17072c00300803b53001234808419c96c053817b5e400060800175010b78803803bc68009a081a47900009c8032080305900713080be08034810146ac801a080009d0597e08028080499700069080d20800ed502ccf4806802c7ac01da083f53b0002c8809a321bf4006c092bbc001e0862a310001e0800e24be9c003625a498000a411954001807c2840044067f8400160800cf105cd6080b60808e1f000394803a08001c901ae8080500824d610001a08034,
  0x81773500012080240800a7f001fc8802a0802593012bc480080ac3ac002a08013ff014d208046080154103bcf48026ab5ed8000408000df380ac0802404cbd8001e08016a908a27c800e4270600024086bd8002a087d24500015480a80811d6700014c80643c497400240803067003f6c810a4a53d002980242a0008c0802bf300120880640801d9f0a950080186bb290003c3ef778012c0800925003000802005d5c0001208010f1001cc4800c6f555400160808c53001008803208026c90156ac822c0801795000ffc821808001df97640c80182ba5f40016080164f0a947080aa061e2c0052080183b007c98806c08003fb670d40802c08105bb0004a880a608099ad0001a48278090091300003481000249fc000c0803afd0434048002085d391000130804e08009f70061e4803c0804955007274801e08001190b5540801cbbb558000ca2675000144b5de800042b4ac0009e,
  0x817c570000d88074646820002e0802405004ee480720289e0001a969bd400582a0ccc000c02292c00368317c8007a080097713ebec800c807b44000a080673f000c78808450d330001408009d970ee488022022824017601f988000a01b38401640800f0d00dc8481300443c40218080138103932c8390021b9c01121653180032080091d1b29b480360800aed0056c8800a08417eb000054802a6dbe10000e08033a1010e7c80220800a8b0019b080542cb248009e08e60c0016936d20000808f5d31000050801e0802a25012d54800c0800b1b09d9b481000805e2b009e048072080013308004a9011bf9001401f730004e1110d400527bf4b00024080051b0af5d880ea04a994004e02e248008001cdf801300800305321ee881be019874011e0c59a00258080003d08000ad0d16d101dc0767780090265358001c,
  0x72567c006c080062b500244805a12a188006808087590003f88184096720000603162c0024d3fb9c007201d6e8000e08036f7035bdc801c792e1c008618ad78003c1bca3003460864f250001d480603560dc005c083861b000424800c1c7fe4003a08001511fbe40800208020ed13e62c80520800d8522f908809c12282000a2080f58d0017f4817a643188006e0bda2400fa06d3080054081c385000270801228917c003e0a2a100042080188501223c82320537d8001a124dd400244f7714002481892c004e50b8b800ae1756ac012c080f79d0025c48012452770014203f984006c0800101080022d014515005a080135703eb20801840d5b00036090ad1d00002481f4080110b05a84480e80804e8b004d1c801e080014b080017b093991008c080235102d208801c0873c97000180823c180001736927880d6082e0670004d4808a,
  0x55b9c000226e648005a08092e70002e480547095c4040608005990033f0810a0800af106645480ca370188003809c938008e24f6e400a214e0c8002408001cd0800655012c91004a081762f00048480a0080029300669c800802b2dc026208021b5001518800c08090e9000db080420800b994c7c1c80380318d4002408282eb00008c8022080051b381f90803208000530911ecc0045758440032080286103c2e081000803c010472e0806e08000b5051dfc80300812b3b000784805a6e4410031608013450b1a7480800806079023a8c80183ab6bc000a100007f220140801e083ea6100005480543e75dc0176bffa50007808059030071808034080011908003df041419008c06dd000088080024b3dcc5080129d88dc00020803c6b0005c88064b93700002c07ca68006a080def5000ec4805a080004f080006717c0a100c23cc85c025208126ef0035f8801608007eb005514801406f6bc0070,
  0x8022250120888018112658001c080422900b040801e32c10c002a10e4500006076b0c00f08c844c001402c75c002e081f3e50000c0803803caf0003c08a1cf50000288040337248005001f77800180520d80028375df8002408006df0320108180080056501f65080ea08005a700ef34865403a4c4000209538f9000010800408000df080015b044a19002a080976f0096b4806209aabef000010800a08046cf0079d4803c080229d02e38c802009865c002a03f0b0008421b798000696521c008e080010108001b7042d81003e04453c008a11f8100042061d9c002808052810002dc800e08001af00dd00801c08004cd04a178803210f9dc00361ee9380024080068300361080762f9d5400a4080279500aaa4828208001cf0088e8801c08000d311784080324df4d4008a08040a902edd8801c08001c9080025f013231000208c11e1000014801201e4480046,
  0x8009495e074c801a080683b002258804620e164001e09cf60005c20000056d90b8806c0800a3d25fc7080fc0807ef1008a9880cc080002f080024120dc4100b40818d31000448800408038e1000450800e0cee7c00520ecd30003808012df0f4ba0803401a7a8003c0804337000fc0800c03a5a8009c0801583004830803c178248010808082fd000468802408002c501a2208144080071f00a698803c8b12200414093830d000018802008006fb7ec9088046080065b0a251c804815252c000c02b20c008c080387d06748c80720a4014300000880243da9c0001002706000208c0560003c01f7a800fa0802f0b00d11c800201b590007608508e5000114831408020e3001b1c81601417a4001e080c253000ae08008171d30005402d448000a080481300051c8092080103f001f9081b07e1ff0018c0a0018006408018a70026d0809008009890427b08038080036d1e5360803c,
  0x80003508002c5099079003808022ed002b88800c08004250039d080360baadc002e08002a101baf8800e080008b080009d6b8bc5001008001b100bf7c800c080302301c08c8042080065b008c1080a4080a8b5002d38802e31b8dc0056082a9010001a081c02ae8e000024ba024001076b7a400800800101080033d031bd5001e08003b3018940800405374800a8080bc8f0035e8813808000e50800101350a79034408006a10c31f081740801549196dd881fe080011908001cd1773d500900800a9715aeac80104281b4003c0fbe14005a08009550695a0800c3d7028002a03ff3c004e4ed3f8000c2bef00001e5aae0c001a08029650054b0802a024a4c0052079c68009608393790005c4807e0800281022a10802603d8a40042080ea710005608012080092f032fe4804208025310007e880880800f95001c68809c08113e300069080540800175daa4388068288178069a031314003c0800e8f004914801402762c0004,
  0x801b5501e76c802a230ec0008e1dffdc01220800049080005904f521001008028d900e4c0800c0806b0500e058803843680800460c531c00b0083aa4b0001e4806c3ae5ec000abd67e000440221c80064080083f072150800e7f887400600810993000604803a0803091055440825a6952e4044e9fa8f0005608001b70167bc803c08061cd002aec80420802c2f02c338800a0313740006081700b00133880122d4404000c2145e400501cb22c00360801c190094a08022378e4c002a08002830074b88008427ca8007001bbe8000e06497c007c4afb5c002a080153d196b30806c080b01500253880b06c777800061290940030bb951c00280800cfb00894c8054080384b0049bc808c26d9ac007e39af40011a18c16c038e08005d17c78b080d4083908000a0801d8703288c80ba0808d23000fc0801e0802e1f0071048036,
  0x800c77046698809c080130d004f8080382a92300012080051b199504801c0800617015c0c800e081a231001dc88088aad4080032421bd4003401b84c002408007f700327c8024299cc40008080042d185dac81ce08061e1001d808010080001f09b0a0807a083b6210003dc802e17721002b454bc08001808022870014f8808209367f500000c80440ee77400480895ba900004480ee0a428001b00800eb7029520800e088f0a1000034807803b4dc0004a96cd4000208019b5009c888030057d48004c03a9b0005c080b6db0015b880180630580036080ab4d003dac80160801327000c30803e17bc9c004208011d101c6908106122064005408003470800551007d4d01e60804601017bb084640a9f83100000880be11ceec00080801de1000e5c80060818b93000f7080065e2314001c0801567014b8c8008080059f861d8480780b246c011208006470c94088012080006d08001f306489d0008,
  0x180dfc00100801afb00ccb48018034d340024386dcc005608c938005a0801915000d8480360800ceb00e82880100d4328003e0bda60f00000481205fd82c001e035c00017a0800e3b5bcd5c80d6080823f00072084a61447ac006c05b96400120831009000868801007fba8008c0803847028a60801c5c4618001e0596f400d8080ed4100015c803e080a5f70058c080720801fe70e698c80040aad41100000c800e080070900ad68803408000a303bcd080300801073000f90802a0952afb0000248036083243700009080420800191080040902784d00a821b214002a100009503f738803047cda8001408005fb380c0080760303cc011608001cf00b46881782b8528002c1196e0000a0800241018e1c8078c238bc0024080888500492c80140923d4007c056454024e0804b0b0015588370080236b0011e8801a080285d003a9c8004067824014048dd3c0022,
  0x956b804ce08003d765bac4810e08ba4000120227f4005c080010700e284801e0800aa904e12880340816c7b0000c0806e41e48c009a1059300018080824f005b80803208000b5061dec8042085d77f0000b880100c02e80014082463d00061080c4023c580008021538008ec3684c001423d494004ed0df780042069a7c00304e07040034233f7c001e08000890339908044080002f07cbe8803a08073e701b9548014080006d070abc816629c3a0006e080189b007c84802a084f2cb00037080cc081a28008209c135100000c83740f886c026e0807fc90004b08002082fa1100005c800c082139d00010c8042080051bbbcf1080300807beb0003d08042daa20c00ba080015b00b4c88016083a4a7000054802a7539a8001208013c303a6bc800246f010002e0ea09c007803a6ec005008009fd003a84809a25e4b000260801bd7013afc8024,
  0x891ae3000090805c08bdf800220800989021fcc80181db3a40006080076d0036a880180800043080039705cf890056080003d0b49bc806c789b24001008038e3000a7480360828b2f000c78806cd315800008080112d02d3d080f40818a310004688006080001d1ad444800c031efc000c0801367001efc803805996c00a001b474001e040320000608349bb000234805608ab3800480df2e8008e3b37cc04400dab3c02c8088d66b000024803608058a302dd80812808120790001d0804e385cf4004e0800d8101542880b40806403002ad0801e08000530512d4802208030a907bbd08006080be0700146480a2082d4df0002408020029a80002208009e3044724800e08012af04a1e08046026094005c08179db000374805e09aaa00020093b20001808008230032b0803636e3d4000c0803cbf01c8f4804602f3a0003602c46c008c080033500533c803a1309680258,
  0x86badd000194801c0812ff5000564805c080088300763c8070080275f0d860c80060e97780030080021d0bb158800205df5c000c0806c05007ed4812408217bb00045c804e15f5280312080ae9b0067a480ec01cb5c02ec080258d0197c4801e01f1e80008c16c18001624f0e40038030334000602e6600024582de802b202470c004608000d3051e288026082a6af0000c4801033c324003608058030057f0803802d0200004080baa10004c8803e6dc43c00307cd37400be89b80000e01f24c000105c57a00060080406100c1e080e458f488006c0801c3d015cc0805c1392980016022ee4004a0808ac700f8688028080285d0c68e88020490e5800a80806b1100cdb8809c02ab9005e20800833005b54801e0804771017e30801608005270030cc80628c17c0002202193c00800cdb9630000048156d25c900040,
  0x8019b116b97c804e0800a7b0bd5088048080281f000f08818602b474001c0856249000054801e0806f83007128800c080006d026e208018080006b080019902cd9100064cd694001a22b7d0002212a614008a0800abd0ad508800808c0d7b00002880700804d9b0010f880063324cc00020803dab0020f880120aaf9c004c08000894b0bc4832608022310958d0822608065f300b964803608007554e2808804446e8b00034118248000608001f70beb54805c098ccc006a054930007214bdf401200811087000474802003b0e4000c01b9ec00401b32dc003e0826fd100066880e415f670001e259f4c02040819c4004208000a302e568802208009f5006264805009ad68900001c813604624800ce01e15401da01e8180046217f7400260f83f000d208054c50179ec8084080aa81006cbc80940830cf10001ec8024ae39b4000c0800133024b1c805c,
  0x32bec0018a032e40002080c2a7000a10806c4a7b3800480801aad003cf880b808000c508000ef023a4901c20ebe5400660802c17009c188050080011b0b54c8800c02ec9000ca080297503f1bc803606069000b612a69c0372b7aea0024008d224b000020804208008cb037dbc809a01f128002490366000320801837001564800a77bf68003003fdf8001a148cf4001663f3a8002c22f6d000040803631000ee880383a64c8007265b9ac00060801421207cf880220804ab100437480ae1d56680020080085d034598800404a58000241353d80006080011b08001750300fd004e08041bd0266d0800c080016f0f44e880780800a4902a9188176667e4c0064b787b4002408033c10021fc80080801c7300638c80ca080305b06484880260caeb9d000004802a0800a930dc9d8805408017cb001d208496aa0f040006080089b00c9a8801808018430933d8810a,
  0x802e07011f7c800e082940001608006415e421480180803f8b00170480180800bb755f764800e086b68d0001288034081969900021080da9cc284034e04fd20001608006a104a7cc800e021e1800880800d85278148800e0802d61000a84800a0f6948001e080013d08031c809608003011bd110807e02286c004e08001070af7b8805c08003fd0687e0810c080a1ab0011b8802c54305001ea08003b301026c8060083c5a10000fc80ba0257b800961af8bc0044082f0c00060819499000278809c1714100004020bc80020080061f0088b8801c10a070002c03cba8001c08001511a41e0800e5a8a7c00ba04795001f20805873019814825864eaf4017e30a980002a080d5b9000114803208007570205788012080d0e7004e34801802171c001e0b30a19000008806436a5f001321000011b07b4c808a9b40a8002a082e1510000b4801e0283980012,
  0x816ef1000978803e08070c70057a480d0080023303a1dc808c4259440048080014b06bb64806c1ada1c01b6706de0020808000670b739084dc0bb108001e024494002e080120d033cc08030081966f000ae0804a08006cd38153c801202ad28000a5d0bc400300829927000204801e0801faf005b3880200800449018808805208439c0044080033ba85f0c800c60cf9400241c823c000a0801d890364f880360800989137e7480301b5f94008c08fdd9900001480460800b1b283458800808006410047f8800a0252b4001e080ce990007688038080099b0649288064080062b004050805408001eb08004ff00ee39002c080b111000fd0820808000a31e4800808a08c51400d208000df06d7b880d409a113f0000208042081b4190000c4803c05950c00703021cc01222aff8002b209fb4c300001480ae197240001c0803e57013ff8802608fda59000014800a025e18011c0803581060e30800a,
  0x80019908001fd00bad1003c045ce8001608000a30c996c807224a908008c080175d0019d0802a04838c0298080145926be6c80ec0800551032f8c807c080678500261c829a4b8c280020d35e3800520dcd64004402109400660805675000310803008008690261d08028080009508000a703d7a1001a83867c003c080022d080041900718d00220806ee3002af0801a15436400104246bc003807a8b400a00802fed004ac48048081e72d00009c800808003733427f480a01d81ac015e18e4d005e60421440026080202d001df8804608000350800139da2dc50006085ffc9000060802408234b300034881681d0bc8004e1163c400cc478f44000c9b64fc000e8484e0001ea6337c0006083739900030880540b4610000608020e7039afc80121abfc000487dec700004080033506c708800e0b00fc00161c4520005a7021a400cc08d4f230000548036,
  0x2ec644000637858800140804e4f01da7080240800dff00c08880f65c13f400d6504bd001dc080078d0c1e5881e40832ff9000630802408068d7006f188026ce8814007e08064ab0009808072090ee4002808039fb00d014801a0929a27000038802e08002f50886bc808672b6f0001008195070013b080480800ed10ea000807a080420500653c80b8080166f00303c80023ec2b8018a08005fbbe75ec824e0811d310017a8804c08015252ff490800c08025e101df5880140800bb9002510800c080a05700486880300835a950003688034081a1b9000090803211d38c00220800095080031d063109000e0800bcb02743c810c08f92b700003c835608009ef008698804c0805d41002490802a08000b3080041903af150006085439b000030800c036588013408004550f8170804c080100f0ef838805042a198003608021a100fe14800c080014b020ddc8070080376102472c8120080134901a7fc80de08049df0013c881d408824890000f080080800fad0273208018,
  0x800e750061f8804a08002dd09c32c805ab8b9a00076b04a74025874eb6c010a039c5000160c4af400180807a690009b48030081fc15000e94801e0812ae7000498805670a72c0052080f001000348823a08538b500012c82840ca18c0004a72a64000c080035f040074802c08228ef0005cc80d20800bf5032e308018080010f27476080040ce4480006952df400a40821acd0008bc80120810505001d60803c77e2280004083a2950002a08080087675900002080a20305bc0012154018025e08004a9050c3c81860800fbb3b20d08004080d0ab001788800808002ab06074880224abf5c00180f37bc0048326b4400444c31fc00460803749000e4080f20286cc00a805bd8402460800a7f00f500822626fd5400180802197045fe4806008024cb03ad7c80020803805003640801008010af0ac7a080b0b31ac0000608007f7025f1c80460801b411fcf988282,
  0x80035b0096788096bfcafc004a3379880064081eb230006308258133ce0007e0800059080006d0fe1b5000e0b568800180829203000428802a08002f9301e5c805409369b700001c8088080029308002e700f83503ec080021d0e8b448108023bfc007208019b505ae00803c04527800824d33f4001208003f500582080540801cb70cc4f880a80800fa103652880962def0400140837d7d00005c80120bdf1000300a4b9001240801f67012408812c080004761edb0806e08001c11998bc80360804a23000808805e140e8c002c08002e70857fc80580801ff309f63c804808162a900018c801a1f83e00136060f2400c0c778ec026a35cee000180803509057db080aa0883fc024c0ba784001811c11c00f6036268017a01d3fc00180801223001844800a549f9000020801eef004f848036127e8000042bfa88006683c7cc0012100001db75fb88030,
  0x801597027c9080d408086a7014f388066080023b006a84801c0828553000084802a05bdd0004e0802047001ddc802008d32c000a0800a630078c0806c041868002a02d45c00320806b87019fd0807c0cb448002495ac30004208000f103276c804a0800509004b38801c08002090298e0803219b394000c08286570000ac80460800a6707d9b88024080c509000a508030080006b080008913e9f100900807a23002c70803208018df0a1984804648cae0003e08000e9080010103248d00360c8df8000603637c002eb51c10017627142c01480827b51000144809e083f7a90002f881380ba938003c1287d00058100001f209f40806c1eaab8001e55bce400ea082548d0008b884380b67a8000c0365d0002408041b700d368804408005b3008380801e08216b300061c800a0803f4100dfb0800c0800529c5dca8806e02a9a4000c080a3c700d12c80c008029ab0119bc807e0276280028,
  0x1e053001961bfc0c02cc44023c0054882ed4004e08007450020d881c20810b9b003e7480de79efb8004c08022bd0d971080a8080a2f7000ae0803e08016cf00193c803c080e2af0006048012080933b0119c8806a0acc8c00b404d2440012080cf4d0001f8801ab18be4008e1071d800300800293007668805405eb9000600800b294f70108140081fdb90001d081440463780198a01978004008003f5a03308807e0802e9d000ec4801e0800aa9061260800c022bd800500801073000f68803a0800ae7069c6c82660804c5700f8d8803010c28800dc0801f9d00321080480800133070380800e022b4c002208000ef080036d02646101160802a2f00247c828201bf10003a080002f08002c53c963d000e2a13600018118070005e0790740024208d7c0018080d98b00039c800610cb300060c0d650005408007e109a248807a0800b2d15683c850a0800db70048808028,
  0xb6ef10005e080109107068c80620800551003070801e0800d3f06a0f480280f2ae4000208000f1287fe0800c0ecdc8002e08001a5087d5c8126082b0ab000060801e24aecc001e02a3a800320634e40006abee8800180826c7b000148806c0c835000122dee0c00646f69cc001e080aea70007f8807a0c6f1c04300802c77001ac4828a08000ef00efe0800432e848005a080035b03ab84800e111c58002a080018d17bbf4803a080011598d84080380800185021010802aac8eec001808009c70025ac803c0804b130240bc8012080224b01483080c02d62b001da0f04ac001008003050afb0c801a08000470ac468801c030e100032080101f0470e4801673eba0001e0800bdd07f65c80485064e4002608011c50b6ff8800a1dd42c002c0b284c007c05ec14018037d8d4005008016ed00f284801608038b70138788060080058101e7088044,
  0x814bf300030c802c12588400220b92c800323d901c0052080001713f0b08044237ab8002e0804e1d0002dc801a08003fd00d1d8807c08000250858c0815c08005a7007c9880440804459010180802a0805045001a44801e0802a9d000dd08238080002b095880802a14be9c003e0801f4b00b2d0801e08161a100016c801201a5300028314100007e029d3c045c080c4f100057c817c0eae7400600800c8312ddec800c0802c9f00880c80120800b29015ab8805a0805903000b5480160810a830018488050069698001007bdc8001a0871e40004408f54004208021e503bbf880140808f650028d0814450ec28007808066f5005d088070080047f07b4f88002095ec8100001c80280808ad7005bbc8032200d4000340800b8900efe88144128d30036208047350006d480b804f94400240801a51009444801e08086f500f228806c0800223c7a040820a027ce400ea080036d028a888014,
  0x716be0001415d16800300808c1d00078880105d7188009c01bb40007408006a3003458805a0803109017aac86f6474128004c0805f27000ba0802c0874b9f000038801c0800c8945a65080260800a7500218c804c0807ba10052d4807e080013308002a100c7b101700b2f1000cc080037700bb78801c0800f4d0034808068081f06700139080221f63bc000c08021c107a9f480303b3c640036080004708000ad145c99003c0801807009a508026276fdc00580278dc00020801241004970802808008e9007bc08018080033d080036d0240310038080042700a1e080221a3a3c006e08006a147fc0080c45cf508017408004e1045ff0805c645c28028e0c87021000004802813011c0068080050900f61c8184135f24002c10c8440114080045545121c800c080931100875c801c080135700a80c803e559148004645138c016a0d9d68001c0809b17005850813808010c90036c0803c0800ae71a980881aa,
  0x839467000288826401f7700072cb3dcc000e08003fd00d6d080280800e7501dee0800208037c900166c800c0dc07c003c0b90ec0016084aea900006080181bcd50006008000b5037bf0801e085cc1b00006c800609f1c8001408000ad080043f030701003608010a5041324804e5799f80010089b6ed000018800205233c005e0e9fb800a40800f6b002590806a1571dc006e1d6da001320800a9397654480cc88a654029a08014bd06b21084ec0cc9e8004e0692fc001608000598b1eb08002080125f00c23c802808000b508000c53d4b45000608b3b0000608000d308003d1063b1d00a80800acf0bada4800c0800e2f034a34802609f94d100001080280800be10b65e080604c2360000e0801da5008abc801e0802719008f08809608228d90000c480640800a810af50c802a080035902ad8080260803f4100392c801c08092f300065480120504780048080be250001688044080766f000340800427f4c8000c,
  0x1da8800a20801bc5037b6480520802b7b053b80801a713dec000a0823bd5000078802a080220901d9dc80480d692c0072b11e90000e080096b003ab4801e042ed80028080538f002f28806e0801d71012c74805201d118001a080169f00d0fc80825d2190001e0800e0901c764802a6652800002af732400a6080bb43000a5080dec85644025a08011810016c0845c08005dbbe8a4880e81be80800260810e710003d4811a277d7800100805d05000b588054039bd00014c84c38000a2e770c00140800869170e4c800608012d1169a808034bd6708005a0cce340030081244b00018c803c08006473100d4805626bfa00028083054700045080380801eef002260808202e6440054080004f080007104964500380817c6b001d9c80408729c400420800089080010171ac01000208002597d8a74802a095fa800a008188c30020e8807e0810073002f1c84dc08047fb016ba4823e,
  0x8005150403e8803c080f5db0002e0805e0800067080010799255d003803824c00185717a400840a59ec00180801ad7002e248046080130716e48080080800161014530806001e49001da9bc2dc02fe080033d0fc900807204f62c0002080095901ef58809c0800ed50031608028377490003204829c000a0800a1f0cedd88012081cded0006848014080074b586234801e05a7f0001808000e3080013d017e61003003a700001c1c88e8001a08017e1001c9c8088080159b0e667c8066080074f0058c8804e08005e700c86480a2301728004e080017b6e59ec80200803581003a9480d80d0a54019c52a88c05720232700030080011908003f1011571004eb4562c000402ce44001a080161904e2c8800c2f64e00084ba9248001c080001321252080ba083ef9b0001448090082570f00018c801e0800d011a4090801408107a1000b4880be6bbbfc002a080044f03ea7880308d15780008,
  0x700e4001604ca88004808008c31048f8802404a01000620824a87000ca4802208000a30800133032749002601e104001c01b69c00aaab6ef0005408025b102732880120800ffb004fc4801608068d1002748803208020ef001094802e0800bb708d918806603816c001e080cd63006db08012080065b04f0a4805408047dd00081c80420e3dc00090080015b00b460803c09d384f00001880380800e4b005a08819e586514004c080c27b001df4800e0390c8003006515800286d58580012080025f08002ef01a0c5004814e524000c0800859006ce4804e106530006e2a2c54014808007b50038ac84568a93a8020a0d032c0002759380003aaf8da400540800565d8f60c800e0352b800720849dd70002d4809408004b1b476d481742fcdfc00320808e2500e1b0805a536f8c004299a5380048450718000408007616fb82080320805ae5003a4c80d2,
  0x2eb258000c0802051028770802453c3e80032082e0bb00049c812008010a30013b48016080022d014a78804a080244306fb3c80121be4e00070498a8000140802e93004c48800a1ce30c00d2095be0003c081ba090000d88062080c2050002a481428ca42001a00aaaa003d25bf8d400520800e170035e8800e0807a27003c34801e080002f08000c7c0d40100d0080038f006a20809c0800b2302ab28804a0803c9701fdfc800a0800047262f808006083b8970004148036080db3100067880020745940040080b867000d7480567e4498001e080fe4b0022fc803a0807be900466880300800bcf0c0648807208018d9195b4c8042080024146bae08048083b3c90000908032080160700b1ac81860537e0001c0800b6561bd68806e0b4d0c00d6057f60008a081517f00020480a802b8cc013a0811b81000148821c0800ec3390eb0804608113510000e480380544fc000a08004c105898080c8245810001e,
  0x8475250002a0801a914234001e0800dfd010610800690ee94008a368e1000a20802d9d02105c808437c8740016080269f056c8880080801a11004f48802e42d8cc000608001850970208042414e34001e0803f67000d20802a080078b04d55c8026082b32500064080461c848c027e08019c7098098818002141800dc0803db50079808008080002b0800137201a7100640800c73002e6880ea01bf5401ee0824d7b00014880040800293c38fd0801a02aa4c00240800ffd0029bc8234080038b035dbc80de184f70001c08067df002e98801e0800d01001adc800c0800c6100c684803c0eb26c000e0260f0000608007c3077434801c0800b03005f4c80ba0fc1f8005008011ab177238812c2ec280001208007cd0178fc801c0b0e8c003c17864400680c0a7d7000004804008070bb00f33c803c10b5c40368086a475000064819874d9a40004080556300366c813e08028db00ee20800c,
  0x478ac003a080072704918880020804ecd00130c806a080003508000e3098401003e080315d003ebc80b4071d7c003a08000470a696880ba0801127006f248012085a971000150803c08c1e31000018800cb8ae800024080010f0c4e78801e080189d009024801402452c002808002cf008afc806608015f71bc40880060822711000084805469e10c00321ac620005a08014d500217c810208011c314a6b8804006bb08004e080089b04f56c8062114f6800820626c40078080586f01278c8018152f94008cb6747c000408010e7002f4c801802340c008c03251c0046a61bb00006030b3400ce0e4ed8007c080046904ed508018080008305aae083de08065930004d4835c7ae1ec004c0801421008f7c8032095f0fd000010801608007d302547c805c171b54003a08000610ad958802608001752e06c4801008063b3000ccc80bc28117c0006ccc69800240800c9d042ca08040,
  0x447ee4012a080015d00d72880982bdcd8002a16706c00101d41ec003601d2c800c6066054000c0800115011cdc804a1ca2100004b4fb880020037ee800580aa778005646d6cc006008019ab000e0c8018080035f0bd364800c082438f000ab4801e087b180036080565d001a84802e080146b0f906080320800e59004204803024d09401129f295801fa0800abd00a2ac84ba08005ad0048f080d80894c7500006080720a770c002c19ce9400060801f91045098803c08019db00ffe080340b2ae80084080975b0004508056080067f004504800a08008f90ee0508024167928000801f7f8000c0805b49003d00803a08008bf00582c801e0800fd1154830808c0807d1b0024f8804808cc98001c1db8f0001e080620900413480b6053d08001e1e36bc002e670a7000140b46b802e2105d5404440804a570015f48138,
  0x5c51000421a87e4006c0800c410032848028080038f249c84800608005093b6598800c59844000200800133080024b0cc281007608005930f6f54801e0810c1f000f788012083f49d0001d4809c1dc7e400388d197c00ee0da6d0001a0347b401b607c3f000ee0800d871330bc80b41ec3b4004e08003b90047d0816208043f101bf0c835a2479f801207c4e38001a080157f0022848028bb208400140800b3f00ee64801804f1a4002a0800125885338805a09191b900001480166977e8003e6387bc009401e984017a1bbd90006e08003ad8d4384804008032a701974c80920800c07105c7080ae08206e10002d480122bf3f0000c0812805003f588024081352b000730808459eaa800240256a000065d116c002409d4a4002208305dd0002b8800e0eda640006ca76e00280a48ce0009608013d90ae06c8032714c700012,
  0x2a8740004a8f50400200820167000d848028080018508001a502ad8d008c0803ec5008624802808a6c3f0000b4800806d3cc00100802e2d001a648044bf605c003a08343f90001e080d208004452ff274802a0806ff7001b1880629264040028127e240014080e53f0056a48198b185cc015a08001f7571c0880ce0f4ccc001804183c008a0218f8000c0806c5b00187080580d206000380805399000950823e0d47e4001208026b30040b0802c055c48001c149340027608195df00018c812c0349d4012016326c004eb2dee00018b699d0006e080efdb0012ec802a0800d8d067940803c08005fb248f488006059bb400c60800b8d082d30805a4d15bc00100802519004fd480180f44c4001a08003c73d9588801804c3a8004c08142430010b0810e080217301107c83b02fc30c042630c3980018080279d013f48801c1b5a000038,
  0x80010f080078d012bb1000a08a507700003c801e0801421070260803008145df0000c0802408052c30006d88044083b52d0003b081c233a024040603c0600170080b91500050081200805d130115c08016080032907c8e4800e0802cff01fc18803c08007cf09e000800a0818a750018e4801208035330770e8800205d5e4003008089570001ac8076020508000e0e29fc00129192280034080887b0001b080240800089083ec8803c08003a910e4b0802a2dac1400740802221003f6481c80800d210214cc802209a800002a0cbcdc002c02188400e4408064019208007f70021c8837046996801dc08072cd0034d0804608025f900666c801e08002cf00f8e8804e08005cf018d5c8042080468b001908801203ae0c002a719bb00038080b6a500af0080280800a7f006090802c0800065048db880d697fc8c000e048c70000a0bc4840012049458000c08001372249408012085b01b0000b48068,
  0x411310008a08001df00e284851a788e68001a0834f4300010480360520b800063871240028080093537044c807208030bf0019f8807e03bd6c01260801a7d000de0809e08005db310b1c8006b05a08000c080d0a3003d4080340804d59002f2880307e2ef8008c080326b02ab208078d068d0003c080792b00e6c8803401e270000808001371db000801e08010850108c48004bc223c001e08000df017b80807e080012501c1c480320806d7f00d5208036080549d00061c80a606c9a80002042eec001c047bbc0008cc3b3c0006081a0cb0008f0806a01ff2c006208561f50000b8813c080038f20e800809202ad640274080a2af007cbc80e012fc1c01200801625011fbc818a09e0a0001a1269d40052123ca8002090ae3800540e73e000ae03b24c001c0803c5b00524480020cde9801180810895001308803c0800e5d302b2080f8,
  0x8009ef28efc080600804c2d00030080901d8aa00048080003d041af0801865bf20007410cf4800b4085ad0d000230811a2274f40060080023301f7e480186fb3e4000a08001511971a8802008017270207e88006081ad59001b948028080281300ede48020080721700037c80780802627048a4c8064081849f00135c800c081fa690003b4806008005c900288c804e08013df000cf0813a080044513530480e8080062b1f76f48036037da000a20ab054028a070418013008017e108c2988240080002b080003b05c7d900f0041898000c08018b90016508074080b2800160e543400026d3868000caa5a80009a08001a300c00c801eb6007000020800a810ac9048012080013974f578800a620b8c007a8c21200144041648002204878c01224f4dd0007208148df0013b48118080063d4128fc8008280f64001c15c4a4007e06847800380806367002828803c,
  0x3cd7400367af70000563e83cc004204d630007808001af046720804028c7a0007417b41800ee08356db00006c801e08055c900066080740862880006024884002808005f300824480bc01d23c00420800a390039e080100800107ae000080aed5a10401dc0a67e40618080009d044fa4809c08008270980e480161117980020080020b01f46880640405300030d97fd0000616eaec0066168e88002a0450fc00120802a2f002ee08030080004f11c1c0800e1202fc000a080002b10a9108044ba26d80022963294001a08005cf00cfd080182d0ee0001e0805c330003a4804c0800cc7001e3c800873cccc00100cf7a4006c08871c001408addeb00003480c608000659e719080a8081782100040080160828dd50000b48518080063d00262c82ac0800aa9001904801008001eb6eca24801208ff58000802a878001c,
  0x800139080026b0237e1006070c760018619cfdc001c08256ab00023480ba06a998000208000674c6f6c800a05a69000443f4c280190080006b07ccc88258080010f01b6d8801808000171015c880320801fd3001a448030080005327c5548066080aced00015880580801a210190c883ea25c04401fe080069d01e378809e0806251019d5c80040800f6b035b5c800e05d5d8000613804c001208000350495888006c6ddfc004801f9b400280800f4f003da4806e080e3c9000460803a08002510800409008f05005c0835ecf00017c80180803f37002a34809015eb6c0084094b787000014806c0802cef00494c81ec0801da701b724805808007575ca63c8048080110b2d38f480361fa64000360801acf1e60fc805034dc84005403469c0010080002b08000e30ef245000c11fc4c04ee50d5f801de0800209080027700792d0036043050000e0800241080038b0064f500048c898c000c0f88bc005002072c0004,
  0x80680300179c801c080006108001072d5cdd00083182240004081c3c002408031d5000e4c804e08027b30244f88002080003510da4c81600800d0317be9c800c69e4b4005012e434002e08008f92387a080025e700c003ab8927800f008165950007f8814c0803a03004f70804e60edd400a27059d000fc0800be91a9c68818a521544004208029c30018c0805012526000540300380010c9d1e8000e9481fc0034080142f0437c48002080045d0460d0805208056ad008ed480800800191039934802e234b70003c3bdb8803a40800f0d00181080040801d21099108801802461800361aecd4006646de20009c080002919e67883980827f800040800cbb00b1908026020edc000cd007d4003001b28400700800d79040df4806c080159102bddc8002080763300f83080040a61b80038080eacb006d78805a29fe540058081006f004404801a,
  0x80002f0a8738807e0811eed0012b480120802923000798800806f428001c08266210002408074c1a1980040080026b04fc98802008012b50014c8807005e9f8011004dcc8004080d918003c08007eba81aa08018080079f232a70803e0800f4f053744802405c0bc02e808018130a79bc8018080259300713c806a08007cf00af68808609355c004c08003c7868fa4805a080326f039600812c2ee6a800801f23f8017208261fd000084811a080037313e330808c05c618001c62b44000f8675d9000300806109000ef0802a0803f3d00a474801c226914006ed073d8002a475d74000a7832a0002a9ce40c003e081ffa50006b0802e081e8a50000b4806c06608400b6255710001e045ed400cc093a74300003480c60800ed1009a70816e0f4abc01e6021398016637f77c001a22d6f8003408000d3973ec081560930b402b4,
  0x8019c70136a0803a0e231401d608047cb0004c081e4089a1e7000018801408008ad0155308006081d1c50008cc8034072ccc001410001010428ec801805a644002e11500800980800f313569f881de023c1c00146102c4001802305c0022033d20003608024d7020afc80aaaab520009408009f7001ba880de08001bb07ae14800205e1080018048ab800de0801d210054c480ee080019100e850806e0801d3900991480ca0765c0002c20d868015a0804c55034b0c80620729b0001e573f2c010608011d70d996881560d674c02b49cd86400220830ebd00075080020bfc5c00340814d55002e8c8008379dbc003a08386390000608126080082100ed8482d8121f4c001248e8400028080035f1130d0801a0f7b4400401fcefc005c0822061000fdc8030323c74000c0806265008ffc801608012bf03b82080300f7800006c,
  0x8002a5070bbc8006080095f0055f08016080100f01a85c803e08001370106e8804e079484036c08002650091cc809608026f5005c78800a080ca9300036c80680800269015d0c829a1ac8d001c8611e40008a146b9c00524cb2e8000608001151205ac800c08143c9000ad4806e08000c54002e8802e080376100573c80660800c31009420803c08314770006188032021a8400b20800b03005160800c0800829034d2880120800827002b74801808388a5000114801a02b600005e08ab857000024805a032070003e06c92c000a08000c191b0008060080003d0738c0800c095778009604a63400420803215001638802a0495fc004e0800043077748803e082d24500006481f6031b60000c2b5a080006075a44002a081aa55000a98805a02946c01340c83d40016024060007e0801c2700c21c8050081cc4f0001dc80880837c430000cc8152111710006a080811901671c812e,
  0x852efb0000e880ba125a2c013002bf74000c08014d52f868c81b208005d5012b0882d40803b71002280806c08000fb081b28800e05575400360803ae10004a0808408085cd0017988004031f50004a1f88140018080275500334c801208019db0016a8800c143210000c2dd0b800280819303000288801e0800aa922466480ce614ef000d608002f508003b30069550234080102525d7b4800e08020c303f2e0802408048ef009d18801e0812f790000c4800c1cff84008a019b50004608009eb001dac80d80800d2b39390c819e080b855001bd88402081ace10002f48018765f9c001402971c0042914468002402bb1000180802719035ce08058136a10004e08096e5001554802005f60c001e08005ad002708803c603460000a0582e4003008082cf01494c8032123298001608498d3000054806208003d103ed28800c0804bbf00110080666d02d4003608a3a710000388006,
  0x800fb30018c4812a0800a7506b80880ecc06ce000820249fc007e080003d060ae08066665dcc005ca8874c009c06e53c016205dc2001a215cc9c0014080a529002794800a0424e000204b2d200006081ce7f0016e480960800f4f002c388058024408004a0c21ebb000004802e08001a50091f8800287616c00a00815f2300021c80360802b3d01d0e8803608019970008dc802c4135e400160807ef10021188150080007f080011903838900a246805401f4051bcc003007af4400305f126c0036161230006c041c08014e15881400180801615005304801e0801e0105a09080d208039ef001704801e080ed1f002f10800c03559800620806c6500056c802e080574d01c51881f21b7aac00987ba9f4001008034630004ec803608000c701e2e8803c8213a0001e24018c002c05d87400060834400040190d4000a4,
  0x800f6b00c77481e0a37f64002608008212f6a5080220800ffb00216c802608026270404208022a4c9040008080022d0c757c802a143df8003c0801fe7017780800a302754006e0800b3f004a30801c08001f300edd8806e08b72e9000044802e081d8b50012608090a87b0000600801253006fc0803c179ce800380800883002138835a0876283000124800a0803f3d00153084d608b30f3000014802a7eac900010080f86f000e70802c0815d93000478803a0801c4f01917c8078489324000865e2a4002a080150b05663080d2dad6440034096e5b100002480420d3bc0014a080d4050065ac8014550e2c0006080483d005218800a036924000602b188001808006ad012bb88054080016105f4008042080047f01554c80803ca264000a0805ad300523880b0081e817000e08801608116e700012c80020859d8004c0800cf70abfc0802a08017e905c094810808012cd261b9480f808020330012448210,
  0x5da20003c233a480048b46d680096080021d0f7b6c8042080006b5074c8801e080007122ed44804808002c5020814804a3ff8a803880805227000e58813a0651f4001c0e1a8c0036080010108001f303bd61002c0800d791f12188070080187f00b6588002083248500082c801608014e301e64880bc080031308003e501ffc1000a08000e5080025705b6ed002408002ab3b9f04802408001af01d274800e54c38000de1b2204007c08005bf013a0480ae08000b3080011b0225310290080264b0055708060c0139000284815c0000205abd4004208017cb003a18800608122470017b480180802fdb02ddcc805a0bf188007c5c7d5000021f8b740046080092b27744080422a9b1c00180295ec003808295670000dc8084080110501972c808a01cc000070080040745546080b003e840021cc9381800840f0280008208004bd080059300468d001807ce24036c02e55401e866f8ec0034,
  0x80009d08000b501984900180801cf914da6880540814779000180804214a53400120800f7f4d11c8801a138c8c01260f12b800280800ce55431c88062080079f1a58c4800a0660300036752e74000608018d100caf8801e0802d71000564808c0801df509fc7c809a090bfbb00003080180800c7306e4008014080141b003d28805a0855fc1000164802208001a300cde0802404fc0800720800ae502f8448056128998006a05ce8c0042080092300c3f08012d692e4000608005151b5e8080740b033801f80808af1002948844a574594002e153e8800180800dbd0014b8800c0820f57000ab08012080281f0086dc802a068e080006080022d4a2f2c8014080010d21f944801c6e763c001e080259701ccb0803e01d72c000c06c78400a008009e31ec1bc805608003ad15de5080f608045af00181481bc0827e590000a4802e024210003608034ff004104800c08000f1042b1c805c0804285010924803a,
  0x800d7902b7d081a60826645000bec8022080016f091800800c080043f17bc68801808020c30ae468804214607c013e080188f033d08809687069c0020080052700bf5480360828c37000a6080060800427022a74801619a568001e081bbef0005c48008080071f099d7c80461d187000b6080116f00406c806c033f0401060805dc7000d80835008000bf080028107c6a1006465029800e40b7c90000e0810a33002e9480420801bf704bc10802404059800e454a1e0001c080025700f6188098079af8002a107eac001208023dd001840815a020eec00ec0800d3d1b12f4804e0811c3b002d88800a080008b22c1c4803808044c9003a4c8046080051b07be88803e09fbcc7000014800409f6a7700000c804208051df0007808018d32a50001a08bfb0f00008c805e084d15b000060802c08024cd013fb885ca02501c02700801ef701835c800a0807beb000a80806e08322f700004c807c54e31c00140361340016,
  0x8006fb7bb73c803e0802a250035c080ae0811f05001b5c802e38f56800120803f7902fb748006080474b000c488018080020b1de4e88024080457f004860800808091c90034f0801e02eebc000c073f1c001c0816d390000fc80561a9b5800d602c4cc02220f127801580803bf501a1288012ad797400ee084d2b70002b880320c2c977000004809c02ff0c009c0800989005a8c802808000950256d480c00651b4004e080de97006b588282080d82f0044f4816a3c98e0001808029ab09be70800608038dd000664801019d0ac005a0800e951a3f1080a20800d8139e88c80021787c8000a764fdc001ac416c000540930825000038802e08005f30044ac800c020b8c00080800c61002e5480fc08082b501681c81ea0726d802c60800b233e1fbc806c080472f00305c80120353c00034104f28003c08000c7108420802008001df04526080d813dc9000a60f1704008a,
  0x7e65bc00b22df738000e85445c00d00800083080026b1b40a5000808000fb00fe5c80164822e000480802da900693080ce0800d69034b0480ae05a9080034080397d061b3082f61cad140046080bfcf000288801a0ebf840028084261f0000cc857e08034d304e3c8804208122b30019b480280466a4006208009230018a0800c44f548001610b834004801f164001803e2d400a2080249b0029b8800e080ac450004dc802e023460006c0992a09000018802408003f1145e008024082f3650007f880020dc934001e0a5c049000008806a200afc003e1bbbd8000a080156b00d764802c1bada4001007c9d4002a20bc6800080800c5f005c08801c2cf700007a08006fd0251d483d808117df0008bc81b608024bb008650844e01c9740042096690000808082610001c0802a080038b00ba7c80280800313223044800c7ff9ec001e082399b0000d88006,
  0x479e1002700800f43003e90805411a5d8004c04b7b00008363f200042019e2c008e08004254f3080800c080019100f798803c080013700f810804801c56000240800f0d0fbce880120800d8b017eec80140e744c00241084c4001e089227b0000588040080305900aba880aa080028d016d5c832e04edf801ec0800815150b40812208019fd054944804c208dac017608dcd410000388028ae64f8008c030170009a05dc54005c084416b0000dc802a0c8ed0001c0225d8003c0800223160620801208ef5c0020,
]

theorem S0 : RSFrame.seg 52065153000000 52065153997484 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410514500100510504114100514500010514510514551554514111554515514511514104455555515455514514514510555555555115555555455555515515555551555555555555555455515555551555555555555555555555555555551554555555555555555551555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555455415555555555555555555455555555555555555555555555555555555555555455555555555555555555555555555551555555555555555555555555555555555555555555555555555551555555555555555555555555555551555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065152991808 0x0 D0 7626 = true := by decide +kernel

theorem F : RSFrame.finOK 52065153000000 52065154000000 52065153997484 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410514500100510504114100514500010514510514551554514111554515514511514104455555515455514514514510555555555115555555455555515515555551555555555555555455515555551555555555555555555555555555551554555555555555555551555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555455415555555555555555555455555555555555555555555555555555555555555455555555555555555555555555555551555555555555555555555555555555555555555555555555555551555555555555555555555555555551555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065153 * 1000000 ≤ n → n < 52065154 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065153000000 52065152991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065153 <= b) (hhi : b < 52065154) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065153 52065154 RSData.cov b hb hlo hhi
