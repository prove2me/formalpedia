-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_38_b52999960
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:20:15.628908+00:00
-- url     : https://prove2.me/submissions/b12690bf-ea01-4867-95ca-50d491b3bd2d

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999960. Every even n in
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
  0x80002b080017b24efa1000c0c02b8003001b378003ebd9b8c0042035078021c035a10002e080ad5d00060c8008080103935f30c801001ea2c00360805f63001938800c029b20001e08001010b85fc800808107470017b48010080e7d70000fc8002080004f37af50803a87cb4c000e08020fb004ca0805233dbcc0072080266f086e0880421bfe9400549e99dc002a073de8003c0800043080016707b661008008000470b5d20813214a7cc00f078079c06c0024224006069e6fc004c023c34002404877400300831d6500066c801a0800175033728801c0803055001650800c080c0650006d880c60c3414003e08176f300187080600801a6b046e108034080009d08000e901c6c9003008006fd017b3880306c679800320888e0d0000f480240504640004205ac400244ab8e400088a02ec006c35e594000c0c806c00420482481638,
  0x8012b3008f9c83f6088050f000068816801e548000408001b100f8a0802408000650800233036439001408f9fe9000010800c08026dd006248806408018370015908044075b6800240800b930c2f8080102fd5a000120ed1ec00421baae80038317f18005204c404002499402c00c01486740002a2ba680232080034701f88480ea2e90e000420801271064bfc81040809469000694800608005510875c8814e080079f0a4e148288080047f01862480ba14cbf800240d3560007e08003df145d34804805c04c003e035d28008a080283d00115c800a08000c108004c102b651003ecb0b040078080008b080035907b8150018a66d5c002408015050023a4801036d9a400321266c8001e080283100bd4c804895d3ec0166080986f0019508044b8afc800843ba6a005044cc468004008079cd00364880060800d2d001524809c0d4904003c0802b8d014ab4801e,
  0x8005cf356684806608c4db900007080300aa630006009e7f69000010805e08010e7002514805604d228009008001e700a2b880f6080016f26ded480100805527002a0c80320add265000008802475a3f000ae05045c0004085c4e30000548060b2c6440008241b7c0066b27450001e08249b30001fc80241fba1c002208079b100307880128ff5a4004e5159280050082d62f00089880fa08001df01bc24809610002dd06db78802c291d9003ee08000c728161c825208020a1012ab080361c655400360890e8000cae5640001240e024008a65cfe8000c0800955d2fab0808001ecd00034080017f36eda88032080059f0366ec802a039d30006c0804fbb0317c8801e08043cf009e14800608003350a3a30802a0800745004a24801803dd8c003c37933c001011ff94002016f87c00c40804e050095dc80e008046a90030dc81cc080629f00a11c8188,
  0x1d604001885d124003024c87c0030d00a7c00540801faf0031d480741b895400a60fbfa000e40865b6f00004880600257280068080298f000a888046087507d000024806e022160004e08019ed00781481c0080556300186c83fe038c9800160800df300402c807a08733db0000f8806c083d1a7000130804608c82c00c6080051714cd78802cbe202000880800065080016103ca51000808034ff000980803c0263f8002eb3100c00120802d1f002f2880800ddab8003008057e500747880f02f8d3800340800511038d60801e08493f70000b4800808049030075ac80be080006d0fbe08816a50e4d400120800137080018d153b61002a020c9c000a06b7d80048080259d01da7880c00800d8100298880560805281007864805872915c016e362f1004b6080118d004a4c804408001991a12bc80060900ab100001080d60224f400060800d1f003d98807e0319d40020,
  0x806d7b000c0880580800c258827388054080017b08004fd013171004408094630099e8808a0800d215659e480829011d000380800ce503488080d808018eb053a7080460801cc900e664816208001c177e380803c08009d9004c0880722e365c00ba024e70017c75abc800ee08012290033b480629c19180252021394003a2b950000920804f750138d480d230cfe8001e08006b968c3148004080c45500018c8026469178003c2cbc3002100808c9f00c010811a3dc37c00161c70d000a2bef0a40006061620002a0fe64c0012080006503b44880aa0800b6502b3f4807c080069d0068ac8018616224001e0345f000ae047db40092080051700ea70800a080028d07beac80ba08010912d86e88308565388004806062800f678496400060812d9d00013080783b072001020855a4500007c80d8894bd40010080bbb100723c802c080114700628c8064,
  0x1b5dc00f232dba800400800101080013d19aef9037208021950ba84c81680800935007ecc8392653e60004c080059901d8088044145180002408038a700053880060803cf701c1ec8052083a9bb0000d8807401b560000405ddf80074080a09d00149080660800c9d021e6c804e080049d01f948802e081470500011480c2080417b005128800a07ec3c00060800949003468803602a1a4004a084f80b00017880520801ef7001104808a0800c7706ab90803c01ebe8005a0b65d400b6078a5800760809af700c18c80024966b800301b64d80058080003dddc778801808029830033a8803808002ab02aaa8820209d5cc031413a74402ce25c290003c33e2f8003e081a1e30002ec803006b0e400120801ca5013d48802a0b2a5c004e063c38007c0839700012122f6400a2080b8af00553880aa080083300212c8070059034004a1c2200000c,
  0x8002e710762882581b96180018a57248000c0439e0006208000e3080024b026aa500ae0800b6f282680801004476000840823ea3000708800e08002a100d8bc804021dca4006e080010fac22208036dddb0c001e8ccf1800f68bcd8c005adc7c18000408021d7072b70804e0800c070015548036047cb800540800fd302f2e0801408011ab064748807e08509f900027480b403b504033c080887b00389c82b810c27400f03dd1bc01b0081317b002e7c8048089c9850000a48012110968001c1ef840002a08000a70900248008080025101811c8046080071f1501508054113fe8003c0268b0001e08006bb061d9480ba07bd80001803489000260801d9906c494803a2db5b0000208000f1080011900f2bd00220800b0300190880320800d4f01175c8004081f69d000b1c800208002bd01137880040bec5000420800f4f0740f480e40802e3f0009cc802405b50c0030,
  0x8038e1004238800408004251bb100800c080045500dea8803e0b546c00060877f6b000020801008007130813c0808017f7400058080184d009ab081ac0801f0108d958819238e1a404fe07db780034080006d08005030489910098087d4b3000080802402d088001665403c0014082ede900026c80180801525001eac805808001190af1ac8008080016fa25e54801c0802f810041f4802a15853800260801d71032c74801608004d50c873080361eb73c003608136e5000b28804815dc68004408012cd020600802e562fa4005a080233508db70802408024cb0e65c8806c0800083023310802008002812477f0800a0800dff009f24808aa68dc8007e1704540030080abf100027c800614c700008c034708008808213fd0001c881406d68c800286e37a80338371078003c081c9af000520800a252fe4005621c0200004081bf2900094880360805093001d1c801a0805c0b0035788010,
  0x8004250ce7b4819a02e868006020ef88003c0801f85004a90802e279ce40014030f2c00103f9e7c053408003df00a02c805cb1be3c001208002770382d880c003477800121a2c34003a08001332ab43080020bade400600890edb0000448010619fec00e00802c7701799c806a08040a3002b6880d20983eab00000c8036042a08003808011631099288006080017b2f245c8036021da000103573c00090650520001804b21000f07546b000140a7868d000008800a82a544004208097eb0017d0860e10a104009c08024d705f99c803c080015b0eb334805a0800709004e70801808001df00a420800a0baad40026080079f00b5c08010041ca0000608001d3008d0c80ae0800cc718f318802001a798000a080006b032d84803e1af368003a0800b1b001dc480fc338f0400300801feb024aa4801409fd101000014800a342420002c,
  0x9624400821bded8000202e1a4000601e308001610e7bc001ea94ac0004a03f844006c08003f50428fc8012500230005e0805b1902301c801207f83000a2080017f02a00c802c051f140022248a90005a85d93400140a8c7c002a080a00d000f4080ccb7e3980052080017b012a5c80505baeb4001c080738d0008c48042080049303f198810e15fdd4013208025f701ccc883326a1e3400900814035000b44808201b7e0039808000ad080042d03f8510052117c6c0032080044f007c4880060800bb9016594801e080011b0173e08030023d4000a20800371033d9c8064092117b00003c80360803fd30055f880300801c27041ad880066c29ac000c022b3c0012080005907dd608048a6383000860801d351687f4806c08092e70002cc800a1fc308002008017332d7d1880280801a51022a2880f608000c501a7fc813808054190009cc8078,
  0x8001194488c08072083e2190000548006080138b013a70801a0804229021944804073d0f4000e52d980000410d478007a0801aff00421480220802aeb00b4c08086080c88d001c0480fc08007cd1168c480600800805c86aa4817208001b7034788807211705403780800fd300b2448006073e4800360804dfb002e44806e080038f6c2fb080780800b47001580812a8e71b4006c08048e50006248230309e9c003c08007552c120c802e0cb9a000306ddac00020088ddcf000080803c081411f001bc8804c08072a30004b0802001e6d00006149bf4002e08015c1029da8809232e984001c029814003e0800599041ff0807208021c700109480360c5360007c080399b002b68802008005b31dc8488096404eb4003a080028104bc4883fc08023c90bee908020080263b0040f082b845b6e00004251a18003c08051110004208012083fdf300024c807a0fa1f8015408008ad609f608092,
  0x5b0d3801bc0800a9317798084320800223207b54805408011ef068fbc801c0800161080031d00e9350066a10d90003001fef00066397bcc00480800445d15674804a08004c703986080360baab401921befb00010080152b006450801e38af5400260e1b48002208574c007a01fab0001c08f260900001880440800e3b0400108078124d000070080a5d3008d60800602c34c0042080080500b550801a0c39ec00224a1ee80006330cfc0072036408001e080062f0a4814803c08043f100e54480ce385b08025009b3cc50000188024085510500003083980800a49041bc080700801a1700276080140803afd0021988066081402f000394809c080115f002d04805ab67200000a4b17dc007a0800607b96e288076028ac4002a082671100007880269b7c040082080010102f838800c0800065080028d0368d100260808f69001fc480821959000042080afd5000aa4801e,
  0x1d754005408021e5003bf4809c080185514c72482ac08001e705ef2c84682338d4000608003770453008020080010128fdc0802a0807dfb00c6a4802a0801a6b0315c88004080074f04d7f0802c0a46680016080824500399c80600800a9300e6dc8062911ae8001808007cd00398880de1285e40060083ea950001cc810608032630007b0811685c58c00301d86e400041ca69400504e319c001c03ef94001e10042800e4b37f6000cc2184d8052a06bca4004e0800c891f5bd8801e080708d00451c804810a5940022080085168bea8803608010a3000e348024d7bc140002198a7000ee023f340038095eb4009a0800ae50b4630803e0800b510021d4800a08000df3d158080a8068310003cbe0f38003208000a308000fb8cb035005e08005b3902418803239f16400700d5e34006c0800dc954c3e480fc0805c7d01ab8c810894314c003e,
  0x801345003d308010c48a5000180800071111000807406a73800224875b400805aace4003c05a94c008a149428001e080a3db0020a4802e02a450005aab861c00320a6e249000008802e0800bb70140dc804a080006d08000d30a66d9006008033eb02da2880580f31f8002ad7ba0400b402e0a400e608028070009108004099310500001880300800ef9217cc8800204618400300802eb7000c14802e0802573008e6880509f3358033073803801e00800aab017fd882380803aa9007128809e08017e1010144808e080009d9d9200804408003710684988004080280d00fc90800e078f9400ac024a2c002c02ae3c002e080d8fb0062e8806c03e610001e0800035080032b0476dd009214d47000060800ceb00125c803a7932300042230f7c00301ea314012851d744007c0aa484000c080018508fc7c801a081e9d70012e8803c91b2200046,
  0x1b89d8012a15bdfc01080842b830000cc801e0804bf700cac8802a047b74008008019930038e480ba44690001423e628c04a40a128c000e08010fd005db88024047cf0002e01d8ec000e0803565000f68801608001cd0800259007f45002a0803a79001ff880080801475011be8801c928cb0002c1d77d800e82f77c8017c08002091a55d0804023e530002409d548000e080007108000ada881f540180d228400104703ac00ce08b8a0003008003f55a6ac0805a09118c001c01f8240104080040907768c80a803049c008808019991e77dc80261b3160013e08323870002e481ce0801a89014458827408000add00b6080480808ca7003bd0806008017090014d0804808027550210c080681a453000060be03c003a55fad000243ae4080030081276d0008b8807e0287dc003e6f617000120801247003eb4807c080041b941a8483f2,
  0x80c50900031880800801885067ef8804608004190757748078153c5402824b96a801684991b801380985d73000018804208173570001a4808056cd340046080022d039318800e082589d0001c4800c08760090000c4807c0800dcd020e74803c0998d8d000024802c080052912ff2c801e41e900024a0c825c008408003ad02f544802006080c007e0274780018094438004c0800acf00d860805c0877345000028805e082130100009c8014026f6c00302f366c002a08007eb8860908042084eb7d0002bc823a08003fd0179f8846e031a0c0012080143b01a7b88046078a5c005608004eb00326080044c2b58001208014d5055794800e0801a1700111880dc01d5200030068b800008080d06f004510802a0800e1d00790c80160800c410067b0809c2af558000e0801a7b039e74806c08004cf1e9464806a080723b0086708024050d780006080056500a4c4812e0f20c0006c,
  0x80003b080014b54c591000c0802777001ca8809608022db031a8c801608009f5002160801414a23800223183e400e008003fb003cbc802e0808ef7012bb8841622223c00043aa1b4003608006b901864880aa4c46ec008805cf7c025a0ce4a0001e080406700490c801e7df348002a08012df009554802e208908000e449d7400420800551009b08805208001eb0f0d5c806c021b1c000e476c0001c00800011c7f380800c06df08000c08045ad0065708024035688002608001df0099748010612654001a02c5d8002a08001bb18eecc83ae635d3804384cc50800060803b45032b7c805a08006f757f5f8800c0801de110ce10803a080097700198c804e080002b502920c05a41fa54002a090768004e2604fc00540807f150003b480242be56400b4080079d027b1c801e080b92f001e1880240801f91035a60802c29e7d8001e26c3a40022,
  0x9f92c00520800065277e6082660bfed3100000480f671d088003a047a8400020801ef70011f0805408208800220aa094001a11d1300040032c10000c1f3c08000601b684000c08e589d000054800c029a2400920ae038059e08018c1019c748054080002b2f78c480128f6970000c0802d89001818801209789c0014043e2c0012232f28000c08004cd017ed0801e036de4001c0878c40024080051b083154803208000b511875080780a166000ee56dc9c01ecbef854002601a1200066080162500c8ec803c08013f31174cc810c0860c2300009c80b0080346d044fb48054084276300016c8052026358006801c43803c0027ed8006401f80000600ee740007804a6d0004e0258cc0048080c767007f5c803c1ad21c00320801387012328807e08000ad0552448004138f9c001a,
  0x867d9300002480021d26a000540381b80042563cb4001c080224f003c54801269250800080800347798f28800c080305b014410805a1da57400be080266f000780801e080010708001cd01d6dd006208012d101a080801e03b74c001e023af8007c34c6b0017010cb1002380800e7d002f40806e08005f30134748066178ce8047e354e7c0030022f14002c0801bd7000944803a0800191b51c1080540332580014080064d002ba0805e081d1850017c4801a0800133689e708004068c58002a080154100281480180616ec000e0800f25001d18805a080028d348544803c01a6b4000a08002d702a8588074183fa00004023b98004a0804a41000f4c8028080431f03d254801211ad5001a41355880032080146b002a1c8154080a2d700297c81b2081fc3300030880be01f61400440803aa500814480f615bab800221399ec0002c19420004e,
  0x80017f080025f0454510014080463301f438803c4a7010002a02898400460802b4b007ef0800e055d54001658d65800b40800653804300802c0243e800540808be1001c00807c08002ab00adb8803c06b73000b608005030f889c80c406147c04fe1c0260002a08616270000b480200800199080028d009f7d003008409270000dc8018081140b0000d480300805cf9010d0c80b2080002b0beed880365a561c004e1140f000840800d2b0b1e8882240ef9600058a9ab5000020b2bac004208c53fb000068802a2126cc00121e8a10000c080a7c9000d48803a080013d142b3c8068083aa0b00023c80661b741800040801fff018780808c08011d107df0880160800049080033d15660d00180800dfd0017048024081ad4f00056480080800665005c74802e0818b2700019880ce083b6bf000064821a3a4cb8055a146fe40004063f0c000608013c3117840800c08013f313684880720803b5f00087c8030,
  0x82bb2b000c78801e2117ac00080802b1300a394801c1487dc0032654e600028051090006603c96c018c04461c04b60800a7f038100824c0800cf10069d8803e026dc4004e0800b8d721f10800c0808ff900710880724dfce4008e08000b3080018501cea900120826f530001d4801408200830014a480ea877708001207a29c003c081417d0003d4801c080098f0041f4802a89535000722724e4004417c2ac00820d6f800026080026b1274748012080011508001fd026e110160080179500da70803c080085dd171088008031688001808000ad1a561880460804d2f000e1c80260265c00016080024b080061f00611500080800d850300d4808408097eb0042bc81c803b3a400a00ae29405660b77a0002808017cb094c5080200806d73019270801e0801d0917d76c808a08003050136008004080e8a90011288008a4d9e8000a0800cbb0b970c802008009a935704c807c0800d8705c9648036,
  0x8003b900567c803008001af12f39c8032dc2040001008071fb0086a0803603a44c0006080364f002748800610d8440032126bc8006cc5cda0002e057b1c00ae08e66800b42ae1c0000229ded4028e08024790639e080a660228c001208011a11b0390802c315458002e7ad18c003c08000b50800101319a0500a20800059038f4080500f42e0000408004fd02029880320803571002fec8072081aa55000310805408454800340807973000e40801e08018430237b4801a087c4d100005080961545dc003480430c002a080021d0565c880547b4740002a080006708000e9100af500e4080478700c9fc851e13ddb801aa7171ac00900819963002294810e01ae48003c19222000161296fc001e2e9de80048500c88005c08042e302e15080b2080023305b17c800c631b6c0008080028103b80c804e0800aed015f688004080011b013200803c,
  0x80187f01d4e8801205aac4004008001a3577cd4810a0800af30ac280808201fcbc0032026558011a1256ec001c521cac008408002e7016cec803208a5c001cc323e08028a080113908ea44800a1e2580000c0c187800381f422800829719dc002ab4f5a0008a08012b30051b4839e01f010001008001070130b08002080033b033ae4801c081165100378c8008080cd51000524801808107db00103c806407b8ac001a080102500a568805401f430005a3d715c006a26f0280072080022d01599c800808001af01156c800401f83c0006056b8000f804e470020409edb2b00000881a4a28fc0016808036070020f08022025e6c009c031674000e080335b0195588004185370001e030a8c0074080049d118fe484140c9eec005a378770003a059a2400842f334c008408049e500033c8024,
  0x8001df016670800c1270d8001c052da00026b9c3cc00a00800e590ab864800c1c3464004a08028f700b3c88024081d13b000320802808004fd016170809e05c9b401ce083afbd0001188154080363b03507082d2080013708001cd04f8d50006087ce00036190cdc01146891f401e0095a64000405efd4007408201350007ac80a217bd08001608acf070000248066088da000080bc8d000780800f29006be080280800209774510803c0800be901ec18800623a7ec0024192c54000e0800125080040f01bc59000a080006b07bbdc800c4a0d6c003c0d230c00800c7ff03000004802a952630000a0801ca3078ce4805c08775400dc0a892401220800f4307649883220401040302351fe000120800f530668a4800a35f4d8000c6e0df0001e0800c9101bb04801203ddd0002a08002a5010254806c0802543006444800609d90c30000188020,
  0x809d9f000278805a080f87700068c80f459b254052408007eb011adc8058080082700b57482d808097d90010f480280800f0700783c805c0849855000044800c080044905ecac800a0805d5b00ae908044083cf670000588030080426100aa78800c0800cb90017f0800a080df130001d4808a08003f1ddbf08802c0803bd10022f08030090b5b3000010801008027e30a36508038037a20000609911370000148058b2fb6c0066909a980036080085f0b841c801e080aaef000570810401dc3800a8050f380142080022d06eae48168080136d090ad481f83f9f0c0438d88a3c001e08005033c148880380828e19000268806c1896a0003008008213afc00803c0b6b48000a0a701c001845e364006e084f6610001788040034cf8002c080e1b50001d080122b8e8c00300804a1d003c74800a0800347020a48804a0fb7bc0024082bce50002b48006081e967000bb0803c1345180018080512300578880fc,
  0x80010d0e670c803c08673930002348038c19fdc000608000ad080096b0163f100040801b650143b880540800fb30043e080664b30fc00481d9d9c01a608008c300f298802e0800599008cdc805a0800a7fadec38801e080014b119a548002378e7800d00550c8000208004eb009194807e08015b5049678833a01bd44028e0800139080031302362900c0080064d00b1a880cc08000bf1abb60801225485c001408019450777dc803c08547610001dc806c0a9114002a8548700046081546f00066c80126a5540001808068170041d08014080eb090011188024080100f0033e0805a080500300490c80360801b8300a10080126bde44003a1a2ae8000808006559808a8801e0ab28c0016172d70000e08160400726a9db000ba0802e3300098c806008002e708003a100d8050054553fb4000408000fb0149dc80720808f2300529880084cb87800665540d40006453ec0005a0813dc500025c8042,
  0xbb442c019004109400180805227001224802a08009f7006678805a32e05c008c080015b87bf84806a0800df32c1d98828408000f13e88b0805e05ba4c0036074088001287bff4000cc826ec0026080144d0022608040116e20003808a74110000508138083b41900008081c808045bb013af080fa0808491004314801e09b04000060627240014821c5400180809f7300029c800608024f5021e50802408003b34bbe788064080024b00b7c080360804eb303578480780805d1700da64814a080011b6cd71080ce08021c700256c801c08077c50007ec8066080007f152610802008014bd03883084c00802b6d01791080380800bcf02e58080600f35c0000c3c0908000c025430003c0e7968001e0c2b0c012001a83c002e20424000600800647012d8080387816300076080013300f0fc800c0379ec00507e796c007c08686150000e4800e2adfe8000a,
  0x800d3f060dfc800a0800c11010398807ec5d63c00a808001d30511a48080ac8eec02140800097080032907943502121a5fc0019008dd45b00006080061135ec00c81521bc002a0804f81016990801808001eb080049302270100760802fa5000c5481820802803001df0800c02ffa80082816fb4005a041dc0008608000892de174803a08017b302a24080483462300036d1ef74002c0ebacc00c608002dd2d1360804ebecb7c0082083c30b0000c080360800647018a8c802a344580017608192a70003f48072080008b03521082d004e710000a0827283000cfc803c1c1c64006c0553d4008c082598d00085c8126080151100399881a44b6b000004d611a800ba40401c00241674fc0032095a3ff000028801c23f3a000ba5ccbbc0044121a5400120e128000347ca77800d80800493006b28805c079450007c080074502239881ee,
  0x800d8d0011a080260801b9d000fdc804808035ef00412c803a080001f1f95f0802a05370c05e808553ff0002dc80324a6b88003c666b90003a0841c510004d480020803b11000e48808a210064002802fa24003808203d100007480a2036740004e0804d810410cc8006080c5db001238802e0803f37017124804801be34007e89ecb000324c840401966bc160000e1c2d1c00060a06ae5000008802402edb000dc0800259167da8806273015c004608003d1873e28803608062210016148168084547b0002f4836806a75400060432b00066080004f0b6fa48006028448000c03eda0009a0b1b9400c20800cc7218458809a980d0c0024c15894004a0c30e8006c08005d501e28080720828c4b00011c8136cbc7f00038080028700fdc0803c08000650800301024bf9007608009fd0218348158080023308003e50067c5000a3a7da8003008003fd1126c88026,
  0x8006fb0063a4822e0802291001fc0807003486000080d8f70011e1c98fc0002080065b0b63f080b260fdd40006082c8c9000060803c08010b1041dd88038019e3800180afc0ad000008801c130b30002608023e30015f4804074b6ec003c0840e55000144802408000b5080011b1b62dd000808098f900df4c802a08004c70055a080280800aed1cc05080ea08016e10d04f480180804291003f3c803c0cf78c006801d804004e080016f05a7588028183af8004808280150003a880c002971800180823a8b000558820a0d6efc03ce2ca2f800820816bcd00039c80c20804dd70005e08048080f937000af0801e0738340036082332300042880300805633000608802a0800059080010f0ed6f502a408003f560a8248032080591b0008988046112434000c09a901d00000c80201f940c002208002c501c920802a08001af080028703b39500120800a21008bf88048080028d1895e8802c08180670004c080ba0803347027a248016,
  0x8005bf19bbf480740382840022590fe8001821c9480054229fb000080801f990017c080120854ec0006030550007c084d1f5000108807e0800557039eac80080f6bfc014808019b10017348018080025f043344803c080072703b18480d20801c8b158c1080380839e6500014080840717f8003008009435daa988004080913300d29080e00800f17238bd0805e68475c008c08006a100fa54800c0800d6916926480360a7bb4b0000088054080028773dbf080ca15509402a66bae10008c06ea98003a01f5cc0008084a84300007480542dba6400be08006bb10f71080ec092ae8001e04712c001e080139f00eea080100801ca300d500806c08007ed5f4048812208000df080032b0648ed00762cc388000e0837beb0002ec800a1678c8008c343c7000465e63bc000e1bca18000408001d3161d00802008531b900004080c4080013908002ef08a2290098c29a880336,
  0xed4a00012080ac630005e4803068572c0040080064900339c80181a78c400062b5ae00044d45e88003a1cc884003608bea8000e0fcc8c0024080a05700b0d480120800971001e10801208005bf3d39ac80fa878a48030e06ee7c001c080397d02897480540800265007b9c8044080013d08001850146ed002a080684b00700080640abb2801080800d8b052ba880200820c93001108800c21f710010c080092f0350e8802684c49c00420afda63000008804e0c794c00a008031ff083e7480a209acc8001808017cb2089c8800c080000b0800239c96a810062079c0400ca3fd248001808004935f22188062099380100001c801c080002f080003d66e43d007a05d0c8002e0800305080035f012a4500b610000078e5bc082d0080028d006fe08412080bee500768c8204080083f00d65c80024039900084080051702105880340237000014194e78001814ed7800160f61440054,
  0x425d54001419709c004663f078012008000bf08001a509874901be0808bd5001e5c8216080114710e44081fe0800b1b045044815606f3580294080032b08db90801008007bb0c8cd08012080025900d914803e060310003a080006b05925c8006080545f021090805a0c252c0012080033d6cfac88008084a5af0001b8803a01c1040048080668b01988480260cc6580004afe3f0008c080406101a27880c40d1eb0003c08456b50002288002080006507d1f480220594f0008a080146f0053f48024080230b010404808413aed400180807ba1012a14803269d6280006133b5c00461213800086c3025c0022022110005a0802f2900801c81aa080260b002b3880f6080284901f37480141e82b4001c0800ad91834ec8086090582f00001080160820a5500023481260834f8700004884880804d290019b8804c08064f701c4108012080f8f900078c801a183d180072080a12f0018d4802a,
  0x8004d504b3e4800695f718002a450bf400e6122f4801200b1328028e21c8740310a8f3fc002a11b9080026034a24005404753c000608012fd0068a88046080fd6d0006248050c7760c000c0802c2302cefc801e104ca8004608044d70032dc80120a3d2800062577b40012066a98003c71364000a808010fd00609080308248500002352e4c00a011cfc400b411c4840090081ad05001adc8038092d74024608772803fa038d2400f80800fe90c23a480048a09cc0078080063d38c7cc804849869c001405d524001008003ad00c684802a06b4c0009c080ee0f001188802008015170194d8806603772c001e2ff3c0006a548604003c0800815006dd4801404238c00480806b93001414803609e3f0003a084cdb700009c802608000e50800295076cf1008e080040919b3cc800c,
  0xa782c00140800e0900d99c80160934f8004e0800283080031301062d0006080176311040080180832d0d0006f080420800047106b248006080510b00d8c080449d6b08008a080161b0047a481fc02bc740494080012501de8480b813f6ec004a083f9eb000080800a08069c10178bc802c0258f4000c107d94005e080035b0195c0809008012230052e080380801ab10057708046046b240090080145909639c80c007b294005056d0f4005a39dbd0001e080017b1650748006086212b0001b88052db54e4002008008db23599480720800c07007ae080c01064e002a60800f0702094482f2080069d032e5080f808000e3022d8080cc108db8015008024af016aa880040800d1f002c40802408e145d000078800c0843957000120801208019970038f4801808088670100bc8072020688000608001a512ecf4802c02e7740036080045500399880300806f5300179880120804ec1004ae4807e1754680262,
  0x8006d36aa6888014a375300052080003b42aaac804a080595d000968800601a594007608009f5645a80801403fe78000c08257d5000bc0807801a3f0010c1fd958022808099490027a8823a092094036208000bf0800107018d310036080314300066480180800a61005fbc8006b3a9c8004017e338000e08000c1080035f037f3500120800a2100dd68809a08023c90013a4800608b47b5000078804a0800c8301b2148022dcd0d00074081c14d0001588004080254f058140801adcd35c007c0804bd90133a4800e0371780058430a58005c08000e9013550801001da90000c8963b800500804a7d014cf880480cf35800ac430ef0043808014330025208014082399f00006880100800a31053c28804808019b5159e2880bc76007000d008001cf080020900ebb100020802a9705030c803602cc000222080007108000d3025c9d00840801df50641fc801e08000c5062b18802e0803ebd006444800e214a000082,
  0x8016e5000e20801e080022300971c80a04b630c000208003f500866080660a181c010c06d61400a409756ed00001c803068e1a4002a0809aff0002008018b08690005e080ecc3000c9c824e080099b37559883f00804bad01e488814894a388003c080016779c1d08014035f0800100527e8004e08009eb4157f4809202c788000a0800b3f010cbc800208035dd019190800402f80800a80e94480008080486b009c688012c6b56c00460800b571a809880020801aff033cd48022080139f001050802c08028970036e8800c08000f1106ee0804008000710541e0800e080213506c17c80a00800f47000ffc811c8aeefc010c0801597001194835008001bb01ccfc828c0800265308004802a080a9fd0004f8802609059f100001480721927e80042080007102ce0c80ac0809fe500305480420810d930001f880ec08015b5002500801039ada00002571acc0046c8ea7000267e7ebc0016,
  0x2f93540696ad5a48001608092ab0038ac80660810673000150800e01ec4c000a0ad2e0002a080240500936c804807934400024452980082b7a20c000854d40c002e08020ab00c228800e661144001c08071ad00d23c800c08011d141394c8080080b40b008aac800c0825baf000364808e458d48004208000bf620b74801e080010d0800301042a6900d2b2e95400bc9e297c018008003f10148c4801c080137b0410dc8002080003d080009d09b8110048080095f676400801008044450067208078087cd050000f0817c08123d900057880720800a67001b14804602cef8007e0800a978046fc801e0814f450000f0800c0801db705bb4880420814ec7000114801e080112d0dc8a882fa05420401920803bc3000c60805c0800f4d17f3f88010080b43d0012488068080033b00bc18800ad8828c005a0813643001d7080cc08016971db008807a080096b0221b480181afb34002208006653b3070805408018b908a3a88074,
  0x82395000260559c40016902f580014021130004c08008bf01b5e8802429f070005a08001b799b34c800e080268f02d1a0801e23af3400060816933000b4880041ecff0007205882400aa0802b8d0005f8800c0f23c000cc082ab8f000068803c1ad310010008001c9080035500d05100120832b670001148078080199902ee84824e08e600012c9e1ec8003c1229f00430080768b003e108026080703900022c801208024d900ece0800a2eaf04000c082f03b00027c809c07ef3c002a61c3f8003cc20d3000205c80900012091e049000014800a036588002a810f3c00f224f38000d25ae0a400600800209208154801e08001b102882080a00800d0f00a6e080480bba70000c08039fb0005b88012080056501857c803008001df08005d1014b2d00260aa6d8004611dbdc004210000490aac28801e0808f2d00f3cc801a7770b801da,
  0x8087c5001f10813802ee40000607ef7c014433407c0064080012508002230ca98d00140411d400066aeb9000280800053043620802008002e70093e0801208003d1006914800a080025900a75880140382c000660556640010080044902a6548014080fe1d0011748016080000d155b8080a81dd150019e08113590001bc83c07368b4009e080422304256880182cb298003c08822dd000170801e0800c41015e4480300800e17253c04801c040bb400200801105066d9480240802011002be4802a080bed90019a0804615390c0078080127d00b87480140804d6500bbe4805e0565800074045538001606d7ac0002080096b004e688024081dc21000460809008051df024a008022080217302c8a480c004419c00a40c021d3000004804e0800955065a0880066b8c0c002a01aa680106080159b0029c483c851782c0316034710001806f600006e025124003a,
  0x8006531c74188080080276d007658806608000b3025ff48018084953b0000c4808e08006df91b360808c045038001c080006b0ee590849413c1a801ba08003f102d06c82f498d75c001a08024a1001588800609446c003a080246b0027a8801409ad3d10000108034165738001e08016a9002b5c8008086508300013c8066206930002a08075910005cc803a0246a8001e080285d01064480020e5b98006001bea80016080048169e13c80662fbef0001a2f46ac000c08067bd00076c80040807bb3015da48032080151f0066388244080016f1e44d081280809b9f003160800a08005ad0556a4835608007570a7f208088038a900018080026512cde08026103a4400160b63e800c66c7aac01c8080013d030d5c81b86a5e0c000c03a994000a080006d08000ef1a9cd1002008537e9000170801e021284001215b530003a080092500a2fc8078080040784a53c8002080003d0c0d7880fc,
  0x44adec005a080018d0216f080e0635c5007360e523c003208083cb00f5c080120818e83000494800c080023b009d9c80185510ec003c08002cf0c4c2480185165fc00460c64e000120800b8d002904805408004a9cfa734805006655c005a084f8d90002008004228b88000c084734d0001e080780801fb500bc7080120803a2b02d0fc808c0808f59000afc80880dfaf4012807e284001c08000bf04758c807e0800a670022208038080303b00181080a0199dd00336032e5c010a050e30029e9628d4003c0225e4001a14c318001c08000e901e1508074bbdb58001608000c7080010f5e9c8d0002080188f006788801e05c414016003abe40090094005100000c800e08ff8000c6cf416c003c01e8fc009a063f78001824d398000c0800a1305460080200804e3700bb4080b208030230181148026077ad0000648f0740046,
  0x80539501de4c80220411f0000c6274380036080227f0323f4801a0800cb90039f880ee68b4340006076ef00024080da2300313880360804bbf000534807e080005308000650f7801014a07c8e4000805c66c000608071ef00295080584535a0007e0e87ac00c80800167016244800a0800e6b011a00802c080b40d0001a8800cb54b30012a0800301137154801e080021d46590082304f4ba00034080184d0023b8800608004e10198fc8008022cc4000c02dbcc001804471c007803f5cc01540808b13000dbc81580801271200bc4823403270401c0039d8c00020a83200064080b64700b148805a4aa8dc0020086f7330000f4806a0801549011670802c043b280076080038b04953c80481585d4003606e250001408004e100cbd8802a0ab0f40018080927d00280c81121a9400000615c5c4001a19b2c000545488e8000a,
  0x2b558002808038e106d8d8801a0814e9d0021dc8010080009d1893cc80620817a3b000cb0800a09f6beb00000c80900800241074dfc803808009fd065d9480a6080281303ada0806e27ec6c00880801aab012bc4846802076c00380801a2d008c548010080061f20324480080800f0d25924480160800b2301c908805402493000f898ef00031e1829b40048080373f01c1cc8066080014b080024b066609005e027834001e0808243012b70800e27d264008a0800377161fc0800a0800aa900eb148020049a6c003494fddc004e072888002a080011b06078c801a0803071015d60821c0800679080083f002c39019809d448004c9f23a000361adc2400869767980186294d6c001ccff2c40012080002908000e39ac0810018080010d080011b203d91001e72d6740012080048b0e03d080900816e0700039082c620558c019e0a3143900000880040ba600007a080180700307c800408000dfb847848038,
  0xb389c0004808137f500145080160b6f0400e4202ac400544c3fbc0086295a78002a0809f9100017c818a0808c7b0040e081aa080079f002ea4802619d00000420fc87400300800b5d00a72c80e8080022308005a700851500502badd4013c2e6b0c00d4083f58300019c82ce080003d31be10805c0811651000428801231810c005e043a28000e0d9ad4002a635b28001c6eb4d000200801e010d9d50801c0802383019e7880c00800191035ef8801e06f7d4005c08012732ec70c802a08006f18e493080220813a810000e4809002958c0062080f503000f2880fa080195b00111c800e01df78004608018710025ec802408b88a700003c80aa0802f4500181082d40800c412b92a8833008000117b5e0880c80800d8d00db88803008000b301c9b8802e08003fb3e9de4803854e78c0036620ae0004c08030a3042018808c611110003a1b1e3c000e02aaa00114,
  0xcaf5000082563a000420800e71006bb480245d1c9c0054aa302c0232141108001408004ff01c6608022080283d009da480620801f990058d8804e0807507000794804e0e1b60004c022cc80012081b18d0001bc80082d733c006608097c3005ba8803ad08f54015e0800bdd003f988048080016700c71880300ce4c80004080001108000d3199fe14068053290004019c89000380810691001420800608010e701418c8022080436902af90807408048a1000878801008000bf0852788198092049300001884580e9e58000408037070004e080601eea600054043f68001e08073e5006e7c80504d9bf4004607ce30025e12986401982a1efc004808007d3758604800e0842935000098801833c088002a0801885012df4800cb6e9f4002a704e88001e01e55c00280802ce10069fc803c0811de5001a64804e0b45e8005c0800a576893b08018,
  0x80188f06110c812093baa40310080329f0065ac80080cb85400280808f9f00e57480680fb9a4004205dae8003a0815cb5000a2c80542d0414006c02036400120800ab5014ac08020041000005408182150005988064080020908002d7020cd100689a38400004080c64f000e58801e01b09c00420804789010b188020080082907e06884180803ee102d468800c0800493003b10800238e1d4001c0800761140d0c800e0802f41007fd880944efbd0008c08120a90000e880be08013871312ec80380812b11000eb480de33937000d6275b2c006c08151b5000114806008000c701823481dc0801ba70012ec80420801d4b00d250803c080008902e6a8800a424d34004e0f5838001808001010343688050080dd9b0004188042081bda90016ac80060858c0d0000988022080616f013314803272278000280800061075b10807208001f3201ec480d202c658042615006c0086080035f017bd08010,
  0x97348000c0885af9000160801824d5d00040080016131023080f2080083305c494806a0983280138080095fb78ef884bc0803a87004ef081aa08380ad000384806c081265300026480020809ef9001ea0806c0ac0b8006610000251966e4800408019791606a480380800a211048fc8018081de9f0009f4804c04afc400620800b5d002bb88004748b30000808022e10cdfa08030022f00000a0254640032080efe1000188800c0ee250002a0bf265700000480de0807211008320820208093d70025ec807acfa19800900c5ee80112080443b00357c800c9a239c003008020690369b4800208016070051b8807c0801247021ff080566c60ec028208001df25d3008156044c74004c0dda540018026424000e0800a8b007570807e08007450cb29c80602f0ddc001e0808a23009088801e0819b9700071c809a080006b08002bd058b79007e08000ad080013301f11d001e48b430001e08080cb00fb7c8014,
  0xd546800020800f2900107c806c0800527271b348004082737300051c800c02fd24002408023f900be8c800e2765f8004c080002b08001251e41a10036080105121711c80120808edb0014d0801e08170ab0000cc803c080067f1babb48006d73670002a08008ef0021848002abb498001e08010bb06dd74804c080d4630055748056c54a88000a080026504d1b48008085e2370000ec803068cdc4006606c0c80030af30e8001cbb2270005a6225e400aa0803d370018b880a00814a1d000d68808424e640001e080059f25443c82e20814a130000c0826401f7e802e40855dcb000050800c0982b80060b8a9d8000a2c36c40032080067f009320807c0805bd500040880203939f8003001a0780156383dec003608031a9002b30800408030df0039788032083e50f00040c80b40803455003b0c80105469fc001809954c700000c805c08019db0acd6c8046080008301f1e88008,
  0x8000d311d09c804265fcd0001412402801cc51f1b000066ebdc4004a69e7b0003a37029c00141775a4003a168d2000542b3d2801bc081e40024605940c00082269e4004808017a5002a4480ae08344dd000178809c04c90000120af3e4004808156fb0000dc81ba08003b91e67c8808a08001371f6b0c800c12d65c004208005cf0035888020080028d034238802a080091d134e3c801219ba90001e08018ad03bccc804e080637f010598801e08006830a97ec80485be94c001e080004908000e91d2db1000a03f8f400c20802f090030b8804c0801c2700c8a080020802c9300aa74801c080592100102c8050080022308002d70182a5003022c2040186074ed800100f1cc800064b9c54002c0e12ec00d004695c02a00801f0d005cc48062080385f00cd1085700f96b000180800751beeca08010080d8a10009c080180804453046dd0803c,
  0x80092565eb78802a088dba100003c80200ef6bc006008035e7000de4800a027660003c080300d0641e8800c0800d6900a9b0807808000e9094b60807a0800b474aede4808e0a9f5000f80800e870469a08100072de0015e05e454004c826bfc01040beafe500000480a605fb68047c03f64000160800425096834805408074e10006b480785e31dc001a08001b1022358804e080268300da24803c1710d4000c080546d00835480220800251177b288006086647b00003c80302cc994001a08023090086f8801c08000f108001370a368100800800a4900d480803608012d11aff8484200e3fe400040881fc10000248024080013d05e4348030071c9400380805ae500064c800a08098bf0010208032080017f01a41c800408003a903ed6c812c0313ec00028dcbd800940800c89047850800cb801280026081201d000214800c080420500c1848078080147100283c81fc093117900000c800e0828eef000950802e,
  0x5624140018bf4af4009c0827ccb0002fc81f8080052f0ce24c81b00b4dac0016087854700003080fc081978005a0803f3b0087cc80540ec97c008408002a101c23c804e041598003c0808461005e8080182d3ab000566d41dc0016080038b15ff18805402505000360804efb00de54808c04690c0072082c027000328806c09ca90001c090d381000018805656d5e400280800d81014bec801e0227a0006c1fd20800ec053450006a0237cc001a0805ddd0003e880460a2c240072036a6800380800b93048148818689b78c058608007cd453b108164338a88000a081d581000474800808001370130648042128500001c1d12e8001e08002dd0123848020080059308b49c801c0e187c004e08007bb504ee88012080040f0d63ec80380cc2b4002208003a10d0260808608002ef00628c802a08041b70190c08030083a439000160804c,
  0x8018df008ac0802c0f4468000a1105ec0030080306702bf8c801e104808005c08000ef080019903dd010064286f08002603b23c00be08210b5000090806c43de38000c080105102268080840867e1d000048837408004c100af90811808091bb0094e08024037e78000e0805945002fcc803c15e64400160236b800300800dd304f2a8808408005570b53b0804a090488b00001c80126ccba800520803f8b0004d48008026204004e080909d0017488256182a240264080035f00ab54801e035d18003608080e7006c3c800868c2cc0048080c3d30044bc800608066eb008a2081ba06d6bc001408e6e91000074803c80bbec003a080e42b00499882d825383800b401c8800018428f30001c08025cd0bede88012080cac30077dc801a0801da5005cc0803a08008dd0a274480125fbf6800b40800dcd040740802a08f07c00301ab404003e51553000de,
  0x801cb70036d880180c4578003c15beb0002608031c7056ac48070080033ba44f5482180800e270132a4847807f20c0312080029501842080080942b0001608008bf00b9dc8072080316100c84080240800139080028d0509890012080119b00b3dc80540809c01000864808c080079f0207d4808a077600000c080014b09ee88800c060830004c08026830007f8800c0d40a000563f8a7400060801c8b001138801808002c5184118802a3ac3ac005e081606900046880607c43b8009808030a90467688024080122b0023908018cd91c000640801a21008238808a080e42300012c8072080007f03ba0082de08140530024c4804c08003d195891480a408053c010e2fa57800100801ebb004698801a080089f0ca1fc813e40cbe80216080009d08000f1069a9d00340805d4101119c80380ff9c4005e08002b352b828804e08000612d6dbc80600804739001e9c807857165c00660800277404520802c352dc800c4,
  0x478efc00080800107051ee4805eb7bee00050080093515704080ca20e1ac000e0be2b0020e0801693001ecc83d83381e40200025ae4005a2cf290003a5b131c000e080469d000580801c545ad8002a08013190163a48006082f26d000648807e08017c9004854804e06b13000b6020fd400422d4e2000360806c9100041c802807c23c0024337d04000202d9c8000646a194007c452f4c0056080c4eb00015880240805399003460800608031d501ffcc805a086801b0000a0822e02ec7c01f60800293a8c438840a080075100275c80720945e00180088a200006080a4d1001c9480040833aed0000cc809c0801915000dbc802a051cc000502108e0001e0802c390065cc8012468ec00036215594001c03906c0030082a67700006c8018069d2c003c08c72cb00009c80060a3ab8001e0816a15000234802a,
  0x1c022800c60800d0f00e5948004082aaa900009c805a08119e100102082360bd0a5700000482a008003479cf98c80340801511045294801208034bb0139988044080004f08000673bd161005e05226c00200cf14c00d6ad05f80032080151f0ed41c80220803a2b00e5508024080519700a3c88056080a1050001dc802207a38801b00800d87126df880260806113000284803608055ed000980804c0636a80018423f7800560807dad0008bc800c080102b02a47c80960219f800120802ce9007ad480362f4d18001017a88800a40941ff100001080d8183e20008809ea90002408000a70800445062869009008085f901468880240d8ea00026080cc0d00013480180a37bc00e4941d940322080043f0052c880d8080044908b368807204328400120367e00008089950002a080052902cd948018082d0f70002a4804e08008c3026090807e099231d00001c808404e6c400162b4040008a,
  0x80075500267c82120827b0300015881088120d8002e07626c003e8999f0001c047e9800240ab510001a096fb3700001485fe080004908001b162370100080802f81076d308010827e50005a0805beb0014f4801a0808eab002668800a080b2d30039cc800e8e6fb800340801f0d03741080260802e79000af480100802f05047a2480300b4d440096257568009608007d306b37c801e06a6500020086578b000110800609fb02500001480183fd51c00a6258f78001408002e70050008018080bcf300013080b208001fd1d1edc840e08004a9086b5081200234f0000608008dd0d11fc83c007ebf400080800eed001d8480340800cb300c3fc800e08004452c4b308024147a88001203a9ac001c0c7d9400020b4233d000008801234583c0012ccaf000070083be8d0005a080260800757010c248060080042d00ca4c804ca0d82c005c08c195700004c80300800acfbe9754801e,
  0x805f35007ec880e4080160700adb080b2080181d0016448072080008b080009702bc09004e09c2dc002a17b968002408007e1004830803c080529d0017e8804408010e7076010802a08004550180ec8034080095903c714804432b9dc034008008bf00330c808a08009a9008688811001a0c8012c12d280006608012530075dc8064027684001a07bfe800788aff980064080009508000f18e1701003c0841501000078809608141c5001cd4800c08010f30011f480080842efb0001048064028974002606b360002a08001513cd71481300800239049d1c80120800d8b00a7e880aaa8b824000c75d32400b2080969d0008b880ec0813e0d00016085aa02250c0006080b311001440801808063eb018450800c01e7f8003e043324004e0b7520001609cbc4004e972b880066080080f65480480507f1d4400880800e75012894801ab04238001251ed140064080066500435c8060,
  0x8025ab018a1480e0a33834000608003a1284d108076080019901233c801a08008e1001bb0800a7463c400d8081504300014480ec0887f0b000104831e0eebc801a408021f5009c10819c080022301b198800e321d54004008021dd00158480e042d94c003408076f1000504801a081a9bf0006e080400806983000de0805608016a902b084803a2c6d0000480638d0004e156b040086080127d0efbd8802e03c4a400480803d730498cc800284fa18001c08037ab000d208068b73190002862c88000260b84a400c0915cec00300a340c003a0800071179ee0802a0862d4006c0801c3d058b24806c0800c07897ad4802408006f153fd8481fe81352802a87bcea8013223044c00160800a21001d5880780698b802781f035800ae5ec084005410292c001c062124004e01ad00002408001cd07ccf8801a14a3ac0036,
  0x100008952267881c408005270208d0807e080166d001cdc80060862a9b0000e8801c080004f03dfb0805601db04003408028f70ca38c803c080001f14d26480360804a5d00079881c81d4f480026080a4e1003d3c800c080015b0ad41c806c1aa39400460525600038080055104efd081c262f0e400d20811239003518802401a2c000122905b4008208003a100781880de0800f5b13e534804e29cdc0005a13f9ec003808002e317f404802408008cb07d88480120800be900fe508064090becf000018815809eabe9000008802e080103f00261c825ea2f72001e6080451100074480a2bdea3000240b09880032678e5400240806631001a5c801e08b2f1f000020801e6f28ac003608040f703d228807e08eaec000a080043f0c9a988024022920003008070ed00cf00803e0801fd3000d34800c0800b1b001de4801225b868000c0819b2500107081a4080202700086880a60804633004eb48060,
  0x8007e127dea4802a08042b50009d08034083d3b70000a880300807a0f001cf880083cdc78005e080280d025efc8068020164002404446400f447997c01741a6634009e080959b00114880281f58b8006e170af4009a08040db01acb8805008002f900e7288024080058f071d50800c08000a304d1e8807208016550304f480c627b6380028060d6800800352280046081afa5000924801208020e7003eb880d206ecf40020080010f3e1b9c80e40805b01007a2c81aaada6c801c00813e6d0001988014038da00010080083f068ac0805a08003d10800647007e9d001408000c1029c14808276e2a0006008002d70460e0803808059d1030430805a08000b30358548084080539f00b4bc812a3f89a00356080184306b4bc803a0a638000560b8d4f9000004802e080179f039a9880ba05e3bc002a08059db0003f0802602123c0054080b3090049c4805e080017b4de800800e0806ebf0013548256,
  0x805c33001dd0815e080069d01d03c80a82ae23c03ae08012470fc6c8802230e3c400600800119571e3c804208000df08003b902c4c1001272f47400720801613003468803c08007133d35c0801e08143270003548062228bc0001208178e7000434807c080e28700063c80560803c0d000958802a080116900b144801617035800480f8b680072087fc5500005480968470980032080e431002dc4800a08001bb0c0720805a080334700327c806608001c100bd608086080a10f006e2c801e24990801e0347ba80316a13604018c080076d70b5348206a9e7880036086f75b0000a4804e275380001e08000e99a1474803a28a610000e0bdd4c006a0269a00024d4b3f8000ed2abac007008022870038f480260801c130012d0804c081f1ab0004688008080d715001a78800a080016f00a0a48012080008b08000a3038311013e08000e30482f480ba022c800410038420006a08ada0d0000b48014,
  0x73b32c000c080295d012d5481d40800115080031d01dd5d02207e134400260800821009fb0800c080085d00cb18801c080025f00e2e0803e08199ff001d5c802a08003f106acf0803a08032750007d4809826fb6c001e1a82b000a02c65b0007428f89800460800b15032424806c059c6400840800017277464c1f40800a7b1054dc800a3ba420002003d6a00052081fab700009c825808149a700072c83060800aab04dc40800606135c00d80805eb7014e74800e080ae9d009ae8801e09b88c900001c803688fdc00084080289f0202d8803004fd680054080649f003c10808408003c7004e58804e0810cd5001ed4801020db34004805535c003003272400060802519002eb080380800029175c0080720800e8f66e94480120813799000b08801c080009d17f340800e08011a107643c80c6b2c29800ca0800cb535ce148152d7f1a0008407f0480030088f71f00006880e4080227f00edd08040,
  0x716ac014408003010db75c803208010f3017b40800c0800199080025700a979001808000b307ea48800c18f920005a4974c4001827d8a400d20848c67000038809c179c6001680800ad900965081f808016a92085e084b4084c780006099d6f300000c80601645a4001e081830b0000f0800c0875d63000108802a04206c00420800d55401a008030085ba750001208048426990009808000650278e0801e0827ec00300801f970089bc80480a4cec00843ca894008a08c7ff300006880066ca63c001808045f700049480be080049d023ee080c00800a7b02d4e0820c086a3030000688040080f8a1000228821802fe4802080800fb3008d78802a4757340020082e8c10007cc801c1f44240066086d6a90000308012080016f01e3fc8098080881f00f4dc801e080ed410010a08082031adc004816e7bc01320800cb911e518806e3b4e6c00181a554c003c085bbf700005c8054,
  0x80012501db5080320800fd15d230c800a08000670800557071869000e080564d00b81c801e082825f0001a0870286f9cc010e08050450007c080060526b400044cdafc001808018c1003a44805c0801a0507d46480240252c40016080ed070048f08044080a69300b6f8800408046c902cf4080902fd2a000c205f2840010080467902a5c4805408002a50067a480420802ba3014c1080060801c8b0775d480083d4c2400108c5c2c004202be90001208003777f46ac8048036e7c002608247f1000310800a2fe7940050080110b000fac800a082b14d000a08802008009496c3b38809404eea0056608b51e300005c80be19e9d80134483df000422cb27c000a8ea4d8001e0dcfbc002a559308002a0387e400f603e1d80024257d00000608029d501011c8032080130d1a5810801c085b9d30001f8800c080035f0263408002080015b41092c800c03c3f4007c,
  0x80233505d32480ba0be7a000c208009ef1d4f1481ce084ba15000140824c080020900992880540897811000080801201e08c002808004699205a48012ba211800420a52640060039e0400320808981006f4080220804e7903f2048024080014b01217480360804c73006288801e01f41c002408000c508004c704af4d002a088032d00015080500800e8f004d5080b21aeb54004403db7c0046aeed480014023330005e499f8c00a80802d1d08b4ac8212c37300034001bd8000140800bcf0091a8809408297590000f0819e080210d000a7480e60a9648002208005db6b80bc801aa358b00076080568d001d64802608006cd02960880481ec668001017236800200468e8000a087bb4b00003c805a08005d560c0c0803c01f9c8001201b324002008001615f84e4804009ce4c0008954f1c00600867ac009007ac4400c0568afc00e2,
  0x2f5080004ea09dc400d2080d951001bc080180801fa50279f08020080041908d070809c080002b0b72788016080636d00039c809e34067002b008000b31a50b0818208003c70080bc801c0800829025c14800c042f9c0006026610000c027078008c0805f09001e4080a226a93402e20a3a55d000008825e080199703386c806408002a19c4af480140bc6cc000c08006fb00305c80040694a40042080adf50001688002080095f01f174800c080169f048ebc800a08e3ae3000018804e0801aff00147c8024080116f00bd548018263e2c0020080078d006c2c816c08000bf026934805608000ad080016704e2210060080041b19352080700800641009840806c08015d7099408812c080008b08ccd080481bc180000c166e180086d9ea84010008005819952a480140806b8901301c80587fe024008c0cae9ab00000481fed6e4f000de03e564002837fa1c00a8084af9f0003e4803c08014451edd648024,
  0x5ceb54001ea3e4500024080006103dae88018093377d000018802a36c144002608012790046e8807808004d50036b881ba08002811a796c8116d82848003c081034f003d10801002ec500018080033d02ad20803e0805219000e2481cc08025f901091480481b64d400bc0cdfb400a20800eb701700082dc1caa880046070d7c004204d5f8003608001af63f144801a303338000a03c0b400140800449004fc4801c73760400420801327003720804a0800f31009e8c83d0080010d20766c800e36e41000281389000020080002b5f9240800c088e7710000388034080036d01c74080ea075e4c0060080215f000e3480604cd9ac00a8080021d01c3ec8032082db290004a8801008003e50d0f08801a038af4002a9350b0034808003a9005200811e0d02e40018087652300018c802a0800883002dc0801408011ef002b5880060808bd900e4d480120800653dd12c88034,
  0x80094f277b6c804e080045d359190800e0901bb700005c804e08027a70005c8862a7f3ed403a802b48c00600c119c000a08005cf0249008020084958f000040800a080ccd100150c80120800b290019c8801208001854c76f4800c08039250012fc800c099667900000c805c93877c0022021a38009008007c9c56928802a0800419185424801e0802149002748806208013af06158c801608002650800805005e090008be33e8001004f3680054073a40004e875ba4001403c5b4002a16d5b8002e080074b1186d4803c08000a3027edc802c0849b9b00023c800a080017501ff9880aa08000f101150c81860fdfd801740812be300166080a81b54d0053a2da3fc004608012b903def0804808000f1080010d065dc1006c07dd48000c0801a690080d08020064b50007c080042d00adb8802c0800445061ac0800c02b508001c7b9ab0002a23bfd4001204dc28006c08000e90800209012661008a,
  0x810aa5000c64800c080505300400c8022085c3800786f67c8005ca408d0001e066f44004e0802ce1000d58809a906a2c000640960800ba1da06c00fed9f47802e80ce218017e2eb6b4011609cef0700001080f008018d70498b08048081a2310002c080b208038e300906c804e15e640001284255c00209b4a4c004e0802da90056c0804604d3c4000c08bca4000e080f8b7001000805808000a30210f08012269db400027c0f28000a0a76f400120800419276ff0812008001cf0711f081ecdafb38045e319a8c013611a9f000600800dfd0018f0801a08001c104aca4801e0d9a800036080015101a6548010080cbd50001a48090759ce4009215fd1000189a9780000a08195df00027c8012080217d0c4218802696f3ac0018080d17100856c800602134000164bc7d400b60640a8002e,
  0x8152b7000528815801c43804a408005d1033710800a08007790217ec801a07b038003408004cd3cf5a0803c084d7bb0000788080b990f80006080127302da548064080038b1e8d8480aa0800cc7007400807c080253d0b18e8801808037a9000978802606c12401b611966000ac6d99f80018080009d28e0188042080008908004d505ee8500120801b9d013f5080180276c0002608003e55a83cc805e083ce170003a8803008027ef0244088006080158f265074802a08003b9218dd880140808357000cd08028080004f08001911d5381008003a780000408000b573ee58803208003d1299e1c80fa0fa020003008011390111c0811a040fa402ee20073000200800c7300347080f401eeb8003e080ffc700107c801808ccfb900004c80060810b000ca08061f10002dc81dc08ae66500004c809a01c1d001a40800557058d88800607a2d4000208496810000c8803a050664002008145150009ec8016080467f02b2188032,
  0x8001b1016510801008002e308005cb008971002409a03800c608006172dd3bc80320800cf7003478801608000f1076674804e067f500074125608007e18cacc00e4041f5400ba0810e2b000130803c08003ad0b6498818c076c0000fc08031a90005a8801608005a70415d480080800c9d001f24800a08027170950b8807e206d840096080144d001f50809c0440b800365533ec013a273818037c0803923001f808012759024004e0b70c00030080925700156080421dc2bc00420802c39006a6880260e3944001808e16e900002c803a08004c70082c8808a0800b1b002874801e044238001408007557e389080460aa16c005a0364b0003208011ef0035148018080cdbb000614804e64f7800084080877100218880a64269e40056080281b00358080220840e6700006c8066080017f1e02d0803c0800cb50fa39880200535a8008e080146f002dcc80b008009eb035f5c80fa,
  0xca63c000a08000df147018803c08008e10087c0807402a488000608009ad4a068c80460804541000b4080180801183014610804e02670c000c04e38400620809e8f00017881780810bbb004ae881c4083b0990000a081921435dc002ecdaca000660800833294564801402d3ac01f22930f800c0080219501c228813e080157d0087ac82040801025087afc803021c64c002e0806079004428802a38dbdc002608023c9024e38801602538c0036021810002408002690506b880661b8ae400060801085001290800e080056500bdac800c090ad2f00001c802e1f7ca000620445e4007c0b0c04002a08107f90019b0801297848c003c0adf64001208ff700066080daf5003f3c80a2080049d0306c081d008018a7000b6083ee0b837400140bac7e100000480060800c1107f3f080460803b0300d32c805439e034004e08011a10117c0803008057070023a08008,
  0x803f910038d4806a08d3900002081572d0005b4807001a97c003034c254000e0802ee700919080407900b0010e8a3e4c02ac037f7403e008002c508003d701289d021cc18a3c004208036070044c080780802987007df0802a0e2a7400163b6430002408004ff0061f880720800e6b383b2c800608000ad040128805c0804a89000b60803a0801a03001a7c80020800209007b08800c05dbf00012257dec003008016071bf9a4800405e62c009608007730057d88006080268101cb9c801823bbcc0044130d3c0016080187102e008806206f1fc005a08000c503563080760800d3d039594801408001370165bc80160800a7b072f30808408052930112988074080683b01fb8085260808bf700036c832608000b55056e88004080153d06c7208042833f64003208009ef09c4b8803647027c002811c2d4000e08001a3013be08052080d2c70002dc8012080b179000eb88012080017f08001850b1c9d0134,
  0x80015d3971dc806c03ce64010ac47450024c08009fd00186881c20d8e5c008a080378d04e200803c080501b027c688046068d6c004e080107b10c56080180800071080011b0e9af1000c0e0d480038080033708004cd00aca900ae031e7400e407dc9c010e32edd8000a7e530400483396fc00ba0915f0000c08000650e3028805c0800a6705468080220803e8703cd7480421f8f180006080051504cfa4804e04c890002a2e889400020800d3d006038800c048220001c080025100a60880121afbbc00e60dc028003a2c406c0014080010702576c83e2080050901ccf882000ad2d800b8080007f080011b2f38c9005408000b303090080480828f00044034598000660c7e4007e080394d004a20804215836c00040835f9500008480180a17e400022aa8a0000a0cf3b400440800295005c84800608d0080088c387780002,
  0x203d70001801cf000024b01f58000a04f77c00120800133068280802c5b73c8005a080bb09005be480240f25240016080007f63ab00800c080fe9b0010c8802009a0e8000a643194002477a7a4000c0803daf00243c812e0ce6c800e4080059f0123b0823a06eda40012700cd8001628671c0048052194000604bff0007808118a300384080142177080048080821f00a5e880760800133010cd4805a0aa5c80230080014b6cc3e8814e0802c87004fd48012615018006608002dd00876c800608000a708000c7099ed102a808003e50303e0801208016db000f34802a6970a800902b3ef8007c06219003200800af30024b08034080016f018678801808001a520af78804a08001990283e4806404c0ec00240209c4002408008e103933c8018080f9410014ac802c0819e1d0003a48024037004001c080a8c7000dec81040805ebb0081ac80d0,
  0x219800046080025f235f8c800e08001e7010bc8801008033ad01876880e6080d5fb00634c805a080947b004d08824609e20c0156080f13700080080100802f6f06afe080a808015d70361b080d8080010f02f0a0800608000c562cc948008a6525400049a05fc007e0800b3f03f6c0802059d580002211bb0c00120378a8002408047ed009390807801ae2001280817311000250827a080e6cb00045c807e46bd20001408024190062c88054051490005201bc9c00440c6e64f000004801e0802ddf03be5880040800f47014e20802a08003fd0f002480260800b7b0163408006080079d048b8c80820aa1f000e00800a1f00ba50810e08004c703a70c83ca5a66c0005602d5e4002a020bc00052086df3f00006c801a080120d1ab678805e0801aa7001b0c802401cc74002a0801f97096ff0804e08687af000054802a01e5a0003c406b18005c080062b020a5084a808446e90002a08038,
  0x8079b7000328801845e668001c01d1f001226230cc01561c2620003a101a6c006803826c010201ef980034039b10004a4ee0a400ba08033cb000c8880d808016d90013d880d00800d1f001b48800608002a1080049d01158d0090082ccbf00009c80663494a00084080035b30a3f8809cdaf9a00054080085308d048806c04dee0000e08000970a28d4814e080037100b688807208012bf26216483da0805b1f0029f0802a5e53bc002a08013bb163a088070080028300ef5880143a9e20004c061c3800081e4e88003608003d70568dc803c3406b4010c0800125080022d06bcc5022a0800a3107f168819008021c7017148801e04c0740006314e8000aa080015d0b5dec8004080217d00159c8018060c6c00360857cc50000488014259c6000162aabb400080216d400a601c758007a02bda4003a08003d7008c108104080b1dd003f888174,
  0xd0b5400a816aed400020801337001448803a08002090e2bcc80240803d330391748014072d34002a3768b00106421524041c0804e350013f480a608000830800089031381003e080351d00061c82a420f8bc001e0800607006a80804a14f63c002e0885aef000030801478bc0800540800565007ac08010081297d0007e0805008025b108920080542408a800244b8dd0000c080089b003688807c0800a6f04440080300801ddb015f60808a2b0944008a0801bc50271088090d77768014c08043b504e74080a608001cf0263f4802012bbcc0166029bf8015e5f7cec001e080018d2bac50807611d6b4008c028cac00ac08329c50000b480e622efe8002808133730009d88018035448001e79c1ac0276080004f080010131c26101160bb3cad000004800a08004c7026be0803208000950800305031ad5000c080160f08dde4803a0805117032c708042080006b08001c90c4f5d00cc080975b002f4c82ae,
  0x80366d004a608070080016f0800293045e41000c08010a52d7188807e08703c000c08048190140ac801413b9ac001c080008b04f524806205a6100010080405d02c4f08006180f9c00082fb694009c081f8ef0000a4804c080245f00a6a4801e5838d8002608242e70000948004059064001408012af00908c802a0840a1b00009880184ed11800ac0801567001d1080085379400022080215b009edc802a08b002300004880420800a2100c8dc80d2639c00017611270c00222253f00018080ec4d0031e0802a03f0540176080076d5ba7a0805e0802755000ffc8062080010102bca080400c9f60002c4658f8001e080ac150015bc80600896aa900005c806c09a814016e0800ad90af0a88324115270007067a850001817c700001801a0d0000608049e7000eac80380800a851013d48036b89c58001052abf80042a68e3400260800e95001328802e,
  0xde224001e0802653022268806621f2bc000a080737f0094088002080043f00c73c80400e5b0c000e02a758008a1f04b4000478309c0080364c9c01060ba7e0033208014cb034f048030080031d235f3c800408063eb01df6480560a50280052021b1c0006080501d00394880840257100066080664d00c12c81e892dd1c03ae2005b8000c073ba000720800eb928a464802813dfdc00180d6104001e080036d015000804401a158004803b4b8003c08011c3002650806408005990a3d888014339f80001011ef2000840801369013a888014080fef5003e3080e89c56a0005cd96f58017a02a4b4006408185cb000774801e98dab0001eb20224001410f354002e080023340bab080240817a8b00148880787248d800240801df51842f0800c079758001e463be4021c0802ddf00180c8422,
  0x800e5906d08080080800df30299508016051834004e0800b3f0070f8800e080557900098c802e080024100d2f0808008000971fd81082fa08006ad068ac4802a1751980034080006b994680807e08527ef0001a4800e0eceb8001c0801edd078d50801404455800ee08032d1068ed4817605a340016e03283402ac05923c001c08059e3001584803808000530a60ac8016080386f000528805a0805a95005d0c8018080362300cf3c802408560e900003c802a0800d79026a7880320800b9302102c802e295a5800d2080116304311c823c92944c0012080064d00c458805239e61c0002065e30005a07b8440058086b8c004e08003df012030802c14fba803ae5999a402263401d0003692b44c00680808e7f00b074805808003370256d4801208011a7170100805a06b2d40054148ddc001208000b5016f80800c12f618005608006a1015de48022150d6800da,
  0x857e470001f4801808128e100199480460800f311c8f008036080229f019074804a080132d001c00804c08001370bd4388078080351d001ae8801e0800df303fabc80480f9dbc006c080028d02d23481100800c070b5cfc80a0080671f000fb4805c0808cab0132ec80b40800e8f00f02c80842b198c00780806fe901744c80a6169d10008a0870e6b00005480c20800ae500dca880a0080997d00661881aa0800233acfdf482b4080098f300c1480720802fdd00102880be080044508004eb0058bd016209d818008c08004cf00a0c0808808006fb00bb5080080816a150018e0801c080107b056658802a06696c0038080018d019fcc800c84b6ec003008004430099dc80400eab4c00560587800028080035b0e60d080481800005c9fae080c20817317001154814e0805ca701ff80804808063c50004b08098040b40003c0aa8bc9000008800c08029bf024bb080ae08971830000a480b82a52bc012e0d200802209f412800fe08073e5000afc8226,
  0x6fc0c00018415d10003605606400b40803ffd004e3c802c2d7a0c007008020e7011bec810206fc00003e031cac03de46ec98002208068ff0013a4805c0800f5b063344807008003ad00ddc4805a0b4e58002408001f300edf080200dba100054084b9110004188012080f4630007c480340805093000714800e58d020002e0800239223f2c803608074410006d8802408044bf0009f0809608009ad004aac805608e14801d8080e25b0001f881700800047080025f0439190016b46804000208050350002d880060808f2d000dfc808208029f3007878805c0800463048d3080060891931000034802e0844141000498802c080048b0aff10807808001f70e174080f00800745002f608004083e30b00004880207f8b08000408000951c59f0808cc7d3f8008e0808e910024cc80b601db3000be088b1ab00009c808a080091d0497a080a40802e37000f888036080335b00155c803603c94000ba08002e71effec8048,
  0x80e4550072d880e002349800b803c4f800b00803e8103d0e880042920e0000c41f6b8003603e8a4001e080236312df208054749b0800240801231001050804a0eefe4002e0800133124b008006080042d049f5c8026c5e52800700800c5f01de98802003551800fa2405c4004408eef4022e435430026e089cc400de08020c5000eb8801a0808747009a3c805208001bb00b7c08080080042d003bc08130080eb810004208002080011b028f0c807e6f2b60002808053ef0002d080020a0b4c00b4035384005a08003a900ac90803408083b9003d088074080074fc9d6a0818435e6f800ce036be4005e01bcc0005415c1f801a0080733d000238816808cc43700005881ec0800209009b50801808004a9030b00804c6a7e08003c06d650001210bb64008c0804ac502239c804208039fb032ef08088080006563fba080b4080035b2f34d8803c,
  0x80bb4f000e5c802e0804ce700a7588002085fa3b000164822e045a8801ea08005d5019f14800e080043f080063d006a89001c08019a902cdf0800608006078b72ec805c080035519058c803a2d8838001e08002092c8adc8018c0522c00380800b5700b344801808016eb00128c812a08266210003488066080005905c034807e0800427025830803e8ecd6c004e05751801c250b0240082080010f019a108150091890004a08038cf000b4480900efce4017a3db7d800300802f4b062be88004147780000c46dec800240801d870018608020080d68700056082ce08001251ce5948002bef4c0002408010852431a88022080032b72b45480240802507006834804a0801d35003758806c428600026a02c08401f808051f50015dc80de08007e10144808006047734001608b1145000018803c080011b5023b0802a083c49d0000fc8036080a05b000ab08036080368f00069c801e081a0a50001388044050e600154,
  0x58d8c0000469aff80048262938000c038cd0001e0a5691500000c80a808001cf080025908cb2d008c0801f4b000adc864e8a8690012c0802a6502f2188010034878001e0802ce3000f3c806608001010147f080300800125080013d0431710018080040703b34080360803275000f54800608004b1adb48880240800049047400802671c87c002803a524003e03bd580012080427d01b334800a0bab10002008013bb000f50802aae577400760805083032eb08014080019108007c300c0f900d008016b5290868809c08003fb039bd0809e0801f67000eb481900856e1b0000cc81e008005b320193c80ba0801025043e60800e04e79c00600802d490029fc80660231b8000a4d97fc005408032f9000bdc823a080112d003c18801208a99c031e08026d5035d1880c20399ec00421c1920001e09a621b0000148078083a837000244801c84465c00386f19dc001282526800240801837000ce08006,
  0x8000e302db2c802208014e3001fc8804e084daef00005480840802803000d2c803ca22274000e0dc5e0001e080230b0797a480640820557000ad480740616f400420800c2579ced080520808fb9003a448044cd472c001808033a3000c2c86ea10c7c000640800f53007d58802c086b60000c2000005574ec880640806e330012c080020aa7dc008e080008b057360802401add8000c08000b31af94080020812371001084807c9f6a5c0032080010f7ed960802e081428b0003b48012080501b0118e0803c0803d370010f8805a85b624002a0802ea5003960800638aedc002a08005d51342808042080199900195c800c080094925e39c800208d6a0005208255190002048012080028d346ba8805a19f86c0032080025102ae00801008002ef551a60801814b4d0003294ff9c010e3d529000340800cb9005088806008038050060188050080169708f138801c1000035080003d0a5c91001e0821107000b34801a,
  0x82a1c90000fc8044af175c00f09a595c0064970e3c0086080429d000440804c08038ff01bcd8804408000df0906e08096d71cf4002e080078b7de66883560804d590189dc80460c6ae000908a8dc00060022f80013808000c50ed210804e1e5afc00200812efb00049c803408969410000fc802022ad64004604110000140273e80058025338005a0801bef0020ac816a03032000c6080d5130020fc800a0800d2b01f500800805bf90006c5c2d1800600806b2702081880eeafb6cc015e08db2ab0000408016a497e4001a0807aa100b860801808008c329b43080282d61e000440829f5d0003388082b0e11c002a080092f4ecc008014089d80b000098803c0804969001ba0804e0803cb5002d4c83be73fde800da08001b700ab1c80903ff7f4004208065ad0006d0800408018f50036788044080002f08002ab3534a1016c0ee398000608003cb820b548050,
  0x1ca6400060800bf54ce72080360805f5d0048cc800c0ff1d4005408007d3026ed48018080130d00b28c80d2080521500b2e0806201ed0c0072081b9b9000b98800a08001e704809c80e00808d0b0068548160080003d08001510d6ca5005a08012970bef50802c08024f701da6880ee67ed44003c08028490007148006111fa80020118258003401aeb0000808000173e8000804e8ea3e400641b3f8400ea0812cf1000138822e08079b1000b7c80e00801fb500778c80d608002f9027f008024027918009e023ffc000c0800a3100223c80a608009c70057a880020801fd300605c8048721e040012681b20001262e454005808001253a0bcc803e92bd500016157e5403080800af12ccd3480182ed89c0058080130700bf0480bc3bfa14025208047290035d880f008028db0057c88028d96e4800062dd3ec00060801a230f7a1080360807d4d00e2148048080283f01a4b4800c,
  0x9ac18800b008004c11b4e28805e080099b0192cc808608043eb00c0208048080051b08005f3006771000408069bb003a08804e02f5ec014cc8a3ec00d60800dbd0202688036082f429000414806008005d119f4dc801808013570056ac80120800c9d04c7e880aa023dd40036080101f01edb8807209ad0c004244a4c00060080394104d080805e0f5bd404aa08003c708004fd004891002a83a66c0026b3ad9000dc14542800564969f4008a1c767800e40fcad0008a0fe2b400068dfd90004009a9b0001a08037f10011b4801e01d78001a408010c9002c088088080d77b0003488044080a331008120808e08013f30049d4807a0a5610001e0804cf302c624801007dbbc001a08000d3080900801c01e6780062081695b000f6480700801c33001584801a3ded100046080013d3f80dc84fa08010e700a1508024034088000a080138b093ad4803c08003710237248018,
  0x351c00012222e94007a032be80022a8d61400180c47c40062022510005209517f900000c814001db7c002a0801d7b000c288024080e7890007d0810608073810108cc8048080018d3cbde48050390e240166081686d0001c880a808007cd03d8d88482402f44008208004a9010c5080180804b0b000ae080840219a80036080df4b000e9480720801a050067c8802c0810f3f003b3080120ee9e4003c08762c00d608007e1002268806208061ff0008b480762b4b98010408016eb17fed0801808070e5001dc0800602ed74001208011810029b0807e16012c00420817c7500019080122ecb1c00a20655b8005e3721a400a8080024b00771c80f0088cdaf0001148122080260505e97885a601d32c001808049e7002fb48010026f1c0018095eb9300000c803c0800e872c76fc80120806b8700f69080361d8494004a1164b000220964e5b00000c80a2,
  0x8019db0032ac800208002d700a6b8805a033c5c006402e4dc007a080547100120880a60afd04001a08003b900c718802e0805293003b4c80726b788804380810ccd00013882d608006bb083b44804e0800fa30012f080a28ddd94004e92f430003803dbe00018ab2090002a08109b70025e480960ddf9000160801eef02f4fc81320800b5d02c160800608014590b880c8026080008903d358807e08015cd000b0c801808055fd0045348006115090000c1ecf08001c080011b2dabc0808c08002a109dad8800c059c900028095c40000e1f47140078081ba7f0004ac824c0ad66c0232884a48058a0800c110028e4802a0800e870048b0800a03db9c000608000b37dbb30805a01c8cc000c08020ab034494801e034f98000608004cfc8048480a4b0708c00460223980008754ce8001c0801e0700fc00803e083a0d500067c801204d8600010,
  0x3af37400149096440006068818004c0800c95007530808c0984ee500002880b80e1c4800060800ad902e2fc802008027b9001d5481a40801feb005b4c811a08074b100044083d20800fb5012b8c8042080a105004c28801608047ed0006548018080296f003a748024080033b008f3480122112f0002a0ca83c00120801acf000d68801a08002e308003c7004f050054081640f000814801008004bd043194804e080015b185f40802a0800e4b041e1480380802dc500260c800c03ef8c004c10895400020838bc7000758810c080121d0058b08006050a24003c0800f4f0681fc82a210b868061c02bb900026080103900274c8022d400a000420810e6500459c80300caa04000c848b2c005007eb6c00520800d034fe060805a42af8c00b66527c0001008064850023a0804e080d5ef000c54802c0c749c001c23e1dc000208072b30016908010056550003e258b2c001c,
  0x80050b00995c80360425f8000a0805d31001b3c801a582dc0004e68f3740244999b0402120805c4b0114c8805a05984c002408001df0800407020355002208126f70032e880660ef0c40014080036d08375c80124773a0001e0805fd5002a4c802a3a7e10004696cc9c00e005f02400ee08018b300091880320a6d2c017a08491d70000508030080059300349081ec058958000436b970005a08002b308003b9005a55001a08000a715065880120801e0100704c801002040c001a080458f02a490801c080704f004d8880140df8b00016080032b05373c800c78960c000c08ae0cd000054805a0800bb7002100814a0800f290027b482d846174c00060801639050b30800a080004f072324805408001c901182c80b45784b400f28651d80268080a4210084a880143cb950003a0803d1b00ad04800c08005950e4da480080e2304004c0802cdb001c44803805d8a40058,
  0x8015413090ac801608522230001e0807208002bd01218c8006080044f263c708054075e58002608019b1023fa4808e080006708001a30e3be1032a02ed1c000608008590186008014080432703f6888012081328f0034ac802a080111516ca6080340800cbb45a2d880620802acd005974802a08018c7179ce0803a031bb4001e08014750d737080d4089dd17000068802a0800e572dc1dc80600830a2700026c80341cd574000208000714c13f884fc020a30001201bcfc00980819d29000104800a080ace1005f2880020ba3fe7000004804805827c007205323000543664b8006c0802d3b00aeb08012080283f0006bc8024080ffef005a0480220b850001260801471054fb48246024a080012080281f001ee4803e0b4c980054080d4c50003a0800608002d70147ac8078a549540004080046934140c801a080eb5b00186880cc01b73000ac0800821002058803e01c9dc006c08028ed012ebc804ea94678002a,
  0x82decb00067881b89e5838001e5b40a4000a07cde80030048a0801860800d4f02673c800e0439100268dc19a0005a08001615b5c0c800e080332b000790805e0800a81001dac83980b668c00102f2b54001208011c50e30a08008080094304a8d0802a26a374000609f91a10000108016083f27500003c800208000a718de80800a081087d001df4808c022e6402f408063eb00ab14807202bcb800a823787800280e7798002a08002650800281015f25003208000f1080010f149ed100940541c8005a0afe9c002a0800137145e00804208019a30c3954801e0282c0007e0b0c94002408003711166c4806c03dadc007408006fb02534c803c080019903d79c80b808109db000bdc825a75b3e000400804cf301c4a080180803bd7000cf0803808093b300248080b208052ff0004a481a60812a37001ed0826a030c1c01d2128778002c55d300008a076a0c0030,
  0x43c6d4016a08007d319613080b40803c85052e68801213ef14002e080121f03e958802408014e3002b20800808008513263908016080031316632c802a08011a725ce90801408000674eb798801c080010f08001d301fd11001e080448f013ca4801208003f17c2870801802dc6000480800f4d007c5081be08006ad0119a48192072670003a080052f00d14c800c20c97c000208378910003e08058081ff9d0001b0800c080001d0800301091ba9402c0801e3d0236808040109e0001b808088030002b080284bb1c00560084839d0000808010042420003204d1dc002808007cd2f958c80b408080c900048c800e1e82d8008208002f5820554801801aebc006c080016f8f7ec480302c136c000608037a90026d0802404828800320a0b0400900807d7700272c802208054e90280e0800c0800a1f0502f8807a26e0ac004c0800d0f144444800e08091f9003820800c080017500f308803c0812ac10000d08078080016f06ce608094,
  0x2ea70005405fdd80066103f1401041abfdc034e08002090269a881ce06cf2c001c082d3490000b48012080014b371ee0802408001673e5b78806c0285c0008c076388000a0807e9b003dd480120ccab0003cadd5b8001e2651c4000808077e10003648052119a1802600800bcb0630f8808408049550418c0801685a0f400320d94b000580800949546f008020080074f26ce40801c0801ea10869e88020081f5d30004588030131348000a0800bf5020ae480a81bc39c000c7385ac0066080004769b520800c0d2e28008a0800c0715ffb48030080236b00e13c80360819cdb0000a8801203141c00600800481040284803c1f517400187ac0ac000c0800065039474805a08110b10001b0802418e0e8004808009ef138c48802057f84800240a8d90000a4f2c0c00120801543061e788060080107b0905b884220867640268,
  0x4ba9800780a9548000804d78800700d4688006208298c3000064808a8a215004840805cd1005538803201a9a4004609bd17500001880540659d00048080027703c960802028c220000a69177c003c33786c009e0800fd3015ab8800c0623c0002808178210006f0804e08330430000b48036091822300004880720802c2f00390c80500506240018080179b00173c801e08d0e80028081cb0d0019088038044be800a209c1e401ae08000c7105798801e08004cd008f34802640381001da080a0b500034c843e0330a001b0080024ba460008054babf68002808000c1080038f03eb690014221de0002211c2bc001e9c2d60000608286d3000114804e364ab80116080446500440c8094463f74001408021f5020f8c8016053f70005a4860fc011c0801c99017d4c803c0f7b9400220a3d58003608000fb6e81948006,
  0x80307100a0dc805408070910018ac830a08973270000608042176154021e0800d850146e080040449e80374dbb7700016081698d0000b48002867dc0001636677400360801a2f0b3658801e38256c000c5efe0c005c84e5b400b4083bd7300029c806a0800fd943ede080680836163000470801c0800b0306e4d8803028501800240808df50021f0802654713c003408059f5000a74800e818e6000340800371018fd8819a08001bb0efd1c8016d320d80120080521903211880980d1b5802a40472e0000e263864000c0808f3f0001b48018258224001e0801613008b4080b80a641000a21441d4007e081ba190002d080302b28d0000e0f3d94004808000e302952480fa15429001fa1fbb5c00846801340010080f85900039c805a080044f2eb84080b00819759001b2080280723f000ba0800b990120fc800c0802c0904ad54801e,
  0x8002570065f4801810e3b4003008003d7008fdc80140800c9d0363c48010087035b0000fc801828bb4c0006080014b0316f8806605dc3c00200216940016207f30006003e49000480800043080013908e38100060a5ffc000e068278009c0800e4b245960805a0a127c002801c35c00a211aa080582080013902900481f4080dac30003348016080388f0045c080380ab9b0009616624c0006080f8810000e88072080bcf30001dc802e080538302fc58801408133bb003e5080040ce5980002080232700afdc801e0809ff50002a88028087fa81000168804a080882100029c8004b0259c0032081ab430001a8805a0813b9500199c808e080079d06df388072080b639000444802cb5c70c0028080856d003c0c806e08008e1078560801e3358cc001e26b438000c08000671077508004081e07f0010c8801408149e90006a0800403b1a8005626722401bc080242900097c800c,
  0x4994e8002a080ce4d000a8c805408158050000e48006051ea000300801591000cc0803608007db0097ec801e08030370034388026103f24007c080292307ed8c80303231e400201291dc006a531ba00062081f8cd000364828076dcf4043a08044f9000c08805e03e4e4001402b6040040080202700f8f4801e08005cb0077b88074080222102606080240800359006b08801c06156000a208073030002948018037c2c001205c2c8004216d19c001a084025b0004f080c6080142f00f0bc8012d8e5a0008e080095909387c803c08010fd0016ec805c080279b002aac804614b0c8002408010873a9f80802a0d824c000259fd38003005b0e80016084170b000054800e08000e9023a808048d5a570005443a9380306080045d01d7dc80f6a45f3003ba683a340060080221b004edc802802e26c001a028ca8009089a868002e,
  0x792700084080d58b005bd8800c08001fd11f9b0800a0898bb7000024802c05432c0046080011503a48880380804ded000ff8801808003b915639880dc08004814dbb0083260800a8100da6c800a08010c90026a0802c080402505e6b8802408010fd00fe00805a0ad5cc001c09087c00147e2fbc0268300a2c01be08001bb121120800a080038f006c6c800808009430f764c800c9c4e0400240800463c05ecc810c080283d0d3b3c802a080bc4100069080120800f5b0013a48006085b61500018080241cc0c800180802b2700199880a40800f4300aac0801608005cf003804800c08ae040044080020b0843dc80040261e4002606406000420800259014404808e112b00008c08004cf01899880fc0800e2f4c49f080f60801aab1382b4847a8818100126078bd40054241174027c4ac8cc004808007510a53d4803a0805d550002a080060801091003204801401d4640004082603b00096c801e,
  0x375c3c0018080025101214480083dda740054276d4c002e85fae80002080059905d1dc808ec9bc58005a08007d300368480860808911000cb882944a3660014a080bfad0014748252129cb80078080205f01a4388288269738000a08251c30001a4801e03f0480032657a0c00460802be7004f38801208209a500039c801a080d979000130802e06039c000e389f68000a0807b17013a9480a808090530046a480620800f950021708022080470f048edc806031dd3c000c0806593000c248006078d08001808002c51327f8806683667c005a08051df01576883800800c950032788072080045d0408d4801008000fb08001a3020095000e0a94deb0000088010082693300052880f80800b9b0256b8802218552c03141884a40166320310000c0800c918ef4b8800c0801b730039c08060080142f04bd808036080576100a3a480081b385c007c03309c002c0800d1f2b8c8c80a2,
  0x21704000a02f6a0001e0800dfd01794c80320804207000b00807e080025702b2d481bca027b401140800f5b104dbc852e1e6068012c088107d000050806424f2e8000821cae8008408083b90007308070080017f00eeb080063bd234000208001914759a08030080125300f9808004080038b004f08803c0801391005400801a080138b00c5d4804c08058730197648060082ef0f00030c802a082591f00066080420803d4300186c806603cff000204a67b0000c0d028800220bf844009604aa4801b008018670075a8803e080c0d70004f481ae081b6af000090802a1c173c010e08024190329a0806860995002e6080ac4f00990c826a08000f1080019900ee51001408000e50e1e98805a193484000435010c00500801d990059bc801e0803079004e10800c080e07b0039e880240392b0001e080c5fb005bcc80049962c4004e114c90002608002f50923ec800c08121db000b248010,
  0x1b764c00a6080025705c37080141ebd98004e08babdd00007481ea08b3cb100001881b808000c7080017f024f59006c3c6310002808000ef0131a080300807de9000240801a4ea664002e080a03900ef10800e080a18700023c802e080158f000e888026080ebc100241c8006080096b0bab20809408009fd015eb88008049138026a0801981000aac8078162a8400ca080a7290004b0826a1a1c0c00ea0800a21008fb8831e0800ffb00fe4c806802941c000a039d6800122ee8dc00200ee87400b808067e50026c4801e089900d0000a8803e36c6bc0036152e90000a34a85c000e0804577000b60805e0810bd70041c480920e1580001821ec500028824a0000260cf7c400460800d81002b98802608038650149bc80d20802921076208803c4c5740000c229138005a08bda850000148004080062b79443c804214ed580080080b903000248804c080701f01e570800e,
  0x20082c02902d67f4014e080043f116388807e0ef8a4000e08fdee5000010803c0872c80042090b9df0000348040080827b005c7c8018080258d0141e4805a0805a1100b0108032101f0c001c080e40b00120c800e0800409012788801c08002950b3d00802a08006fb00cfb48012c07d8800b408004cd2ffbe08038080089b02953080340a4f88008a080028d08005bf00669d01580801d7500208480fa08b17000500f2c5000240822d8d0001488078a58258002a04996c001804bc5c00a00806e290008c4803c73892401e8082b8710004cc804208039010031a88022dc7f34003c13107c003808000a70d00e48010118e6c001272e6e8007e08000c5127cec80de13b00000440b5f280078080586f0032088078080038f04259881180800511067e48802c01f510010060c450026c1aece800ac08002090596a0804a112594000a084d02d0001f8800e,
  0x3e13800065337ac0048080a3c7000ddc802a282298002208002e70171e481220fff7000b8082e9b50008a083681528d0000608000a30f2ecc802a100141b007750802815b460001210c8cc001408004e11a3bdc808a08017bf00764080520800dd302358c804e08037c90037808056080147100174480100803e2f0115448020080217300563c800a0e0460000208003b30e85748012080094f0068a880b22631e4036e080017b0b6138801e096034300001c80420803b1b0011d8801c080187721f30080ce0808e1f0008b48024080601100ec5c801e0806fcd000a60802e080b53f002db48020082a21100061c8402080024b00bb40802a08005cfb995c4800c06f6ac0016107a780024080000d0800337129c61003023610000060e49cc000608058d3025c3880300853a4100004880020251d4009408008330dcecc800c03fda4006e87ad98003405c400000208016eb011cb48076080356500135080f6,
  0x7b8fa404082773f4009c020e8400225432d000080800dc91ca2008040070680001268501400c602c970002a08042f10004d480240800d81006ce48024087277300008480240800185099e9480300800755004404801a083844f0000b0803a080e1bf003b348006080402b00153080380879535000020804e0804789000554801c088dc400260803ad500580080420800b2d0b94ac802e08003f10a06e0802a388a1c002a081cf2b0009788060080b40b008d188012048d44000c0800c950096b480725486580014080457d0006b080100801b59009e70804e0360b4016a3891e0004818ccd001200d86d00028080009d08002d7019141000c01efd80002080c3110004048082080346900066080727a6fdc005a080095927a9c880840800313005a00813e5b823403d80409140044080984100e63c80de0800df30a9c30803a6f35c4001e080adcb0001e080180346500014,
  0x1821d0004008043250178b0801a08004090137548028088d4c00124602d8000e09fdf40046465a20001a4e4fb4001008002cf2217cc809011a024009c7bbfdc003070680c000c14bfbc004e054ae00044051ab8001208010a500df6c80221f90b000a8080189d0104a080140a7b4800be08037010590c480320802a1d018e48801c1547a0003e13261c00b8081272500024c818c08006110083048618100000d0800043276d5d00542e63bc00b0080016f00e27c803a09131bb000030800618384c00143c5ddc005a0801c4f020f48806c08019330f03b08028039360003008016db002d0080120804b0d00969c801a050cc800362fdebc00340639840008080075119c87480180804505000e0c804e0801ec1000938801c0800a3d094ec0812c0803ebd02db58800208015d71b21648016080149902d4c8808c08f36001d408001e7080073700e4e902ee,
  0xbcd43c00a2080021d07e818803404caa000620667b4004c080058f023c7c806005483400d22d0120000e0803f0d000a9c8034080011b01cd7c80c833e99c03780236b4012c07ffb4000403d71c003c0b7b9400b093e5240082080194900cea08054080024108003f10098b9005a049a94003e3c96f800420800fad0c60d4806408008ad025a1c8066080112d064470801e08d180f000024805a1a86800012063b64008c8a86e400400803707021894800e080be750007e8801e1888ac000c141a040018089f33700002c80a0088c2cd00009c80ae2c8de80042080443f0008dc80aa24b6f00036047da40034c181bc0476080146b0889d0833608002f5144c4c800a0802c0909f030804a0340040004080118300a47c80846e83d400180802bfd00114c802408003fb09dee480265762d8001c080098500393080200221900030,
  0x80021d038328801217c304001e0859c2100013880080801003002be8801c15d41000025305340028080476f01d22c808a0915513000018802a0801fe701c854801469571c000401f6d40018080078d004c4480320801279002dd0804c0800115080016f0258a900124d7f54002a0968a0003001f2000006080002f066b7c8002052d50003c6316b8007008043a5001de8806227dc4c0004080d3a500063c801a0801d9900093880ac026040005c40e65802b005e2d802540824fbb0000808162080504700772c81c22bd5880010080c307000c78807231899c0012080013708005bf00d4d10008080002b0a1000804c2cc3e80012080c3ef00090c804e0688f8001808214b50001f8800608000c707d85c803c084105d00012c8014b11e1c00b40803215002e7c800a98a3f000300323d0005c080013d03a0e88046080931100bd2480180804c930009e480060800277013a108032,
  0xb5505c005a08012b302cb5881de08004630155c4803c2ecac4002a01c560001e0b97b4002c05758c0016080026506b76081025705c400680800c6d0337e4802a0800a7503b698801e032164003608002f9010e108004080564d007248802a1c26e40032038b1000ba081ce9d00008c800439d85400c2081aa11000d30800c01e6b80762063e840048089275300007c800a147930001408002a10080c88030cd737800040800b23004440802607a2fc006c08100b5000ba4803608eb9df00001080721963fc000a1547b80096045ce400060800097080025f10d28100860cee9400040a7964002408002650083dc802a1b6390001208257b90000fc804254a428009e08004490e13948292080059901cea882660802e0d039c04807c08041ab00261c80860271180120080103f0032c882c4080ce65000530802460a46800045eabe00024,
  0x93d458009e029f84007008003b3320b44800e080513500d13080cc611fc800d0081a55b000438804e831564003656ce500098084075f000040803c0800ae501b75880227b4b6c0002294a00006c0800fd11b0778801808001df016978802a087f7f300007c8022088b805000060800e0c365590000048024080972b000ebc80c008011f513e64c84a8080d69d0009e482be0801b2f0062d0802408004b107c7b8801408031d500f8c0800a098f940062024cf800600800e6b0073b8806c164990006c0800067051d88800ccf16a0002a0805297000fec80601ac87c000c02d50c00ba080c45500074080100800d2b268920802408001bb080074f00bb09003e085f21f000034802e08001d3018c0080207786c000301bd220002808025bd00a770806e05428c000a08000bf043560800208003b903c88480ee021240008c080158f0805d8839a0807277006504818e08c04800700803ec5004a88800e,
  0xa2585000620807f870002848048080199700440c803608051f7000310801e0804cf102804c805e0a02d8000c080188f013560803004f8c001440808e790002b881ca0807415003b9c8048080131903c77c815408093ef000414813e1328100048065fa001742d394801f801a3b8001a155f8c004002964c0038080120d16ec64801c080011508001d3040e3d000608030d7000f60807a080137b006c5c80305cd9ac001e0803085003170802a08004690078dc80541733d4006ca6d6fc002a0801c330029d8801e08001a3018fdc80780c3ad4f0000048004080430700485480ce2897d800786209d80064083eabb00012080ba0806a7b0029f481760800b1b0175008024087101700002880c63d05c400a208041cb018a8880b42c4e80031601bbac0008153b440022080a82b004e0080669a61ac003608004cd1394b8803601a7240002080ecdd0008388040080374502635882b8,
  0x286ff400be0801c270e305881860806c0500029480b401b7ec00120802149000e7080180568e000500d7d400078021710001008005cb29553080540c7ba8003208bee9500002c8048085196700004c801ea974f80064081af8f000d50852808003290072c0803208115400360801877002230807267241c002a08004eb002db880ae0819c1b000184804008dd783000054817c08002a111ab7480f60800bfb0b79e8803c11720000ac3829f8000e080201b007a5c8006080d2e9003e80806408008590c00a8800ea075c40064080008304f19480420802ff5077010802a080f5630018fc803c3dd46c007a08003ad02da70803c04a1680136080205101895480240800f4f00146480260b144af00000880ca3a0ee4005c58e23c02ee0802c59000d90802e02c244009225e290003008156770003b0800c99b6480022161c94005a08002ef058e00801e1b0a74002a,
  0x8785c015c02bdfc00288778e4016e080e4f5000270809c0800011080007f1f28b900200806d930009988034097d70003808000f10e0380817e268bfc03c608005770075d880480800371400e48801408023dd002e408012080017b04dcfc800c08017f5004c04800a0800f25592950803214116c0112b1940800060cc54c00b6080079f006f5080300800af3002f30804e08019a30051d48024077fb4004c080076139fbac8002081d7650002b0800a08016e10dbbf4801a083537b00018880100827c050000d880449d20a00010171300013214c15402840800a6700293c8282084b1b100005081720804a23008e4480147600fc003c08096d100a384804809a864003434d37c00300d0d94006e0801181001fd88028183b88001408015910f95e08066095220300002c80300804c1501033c808a86722000dc0ff43800bc08009590057508004080159b001e188012080006710f2fc8050,
  0x571c980002080052f08af34803a08000a708001fd042c01000c034ff8005c1cdab0000605dfec004c2e5da402c008093a70009bc8466101040001808720af000030801e4fccec00b611da280028097ba80054076d10002408000e908000f16d855900020303bc00120800d79356b00800c061b6800480801b4101c358807c080002f08d420801a06b0d4000407b54c003c080d5b50016148020cdbbbc002a0800af1008ba8802e0802c8708292c8150081267d000e1c80542a8a24004a08000e908003050148610030867b80003402d9a80032771f2c0058080110503de3c806e029ab800280820179001068802c080c5d7000b8081f8032210043208096e500695c812008bd3af00001480046951e400e408000a30f2c04801e0801dc501a8e080023fc4ac0018be39240042080028d03eb58800a08144670003cc805a0a6b6000242aa7880032,
  0x4b4068005a01ba140012445e0000240806e77003a68802a0800089baaa7c800c08007090041c480ba08009a30023b8802408196750001b080385d7be00034082122f0010088024080008b862ad0800610fc2c006c028efc00420800713024c188036080013d01bc3c80120801ee300f6188026081002d0032ec81127a092800243210c000780800ffd10ca1081e229e7bc007cbb872c002408001b706c87c806212e13800100803ff10135a8804e080010f08001c10e2045006e1f5df000a0080d40f00795080f8080005908001079f95c103a008003719b4f00800e23b7ec0042080028d00b6e08046022e24010825a5d4002a2af0f0000832e0a0006a080040f0ff4d48066080440b000b40813a042c040012c78a48005a080144d02485c80161dbe78009e08012471ce194808e08181b10006f081820811e3d0002bc800a0fb65800180802635010128800888f7a80010,
  0x52964002802319c00420800199023a9080020800b9300b50480581a577c0006248d900026098a4c0042090d4003d67edb3c005a0805d190005a08020080103f0818e084902c26800018080167500bb50806091a190000c0800f4d2f3d78801e0830937000054802a132828001808039a10110b88020085efeb000118800c080015100e66080245e5fc800ea080026900b4f480240810da5003794801608321290002d08014080224f03b5d8800a080170f00ae24804a0aa800003c080886100ba28801c0806f6500f570807e07b84c000604cc3800141c82e000120803095008a6480e4080fc37001c8480220800029140790847cd45cb80462080048b009f5c804c08000670620ac803c081413700218480180800251007bcc801a08018a71a2fc08016048834007808003df06120c800801ba6c00121e6650001808000a302c840801c08006fb0c9978800e08007eb002894800a,
  0x8637af000244800a080085303f93080d46b8e280096028c84031c2f4084030c0544bc00240815035000ad48014cd0cfc009479df1c02760800347005b38800c0e7c90005a2a2454008a2252e800260407a4003608007db2b4590804008007bb0c1290802c080102b001e58804202a19c0024ae7a9c0006080fc6500082080545ad0280036099077700001c80040832a1100020480320801c27021e2080280883dd900003080480808e15002100802c2324f800ae02656400e8080238300d10481c2080a1fb00046880440b4c50002e080f65b000144803e08028d9004268806c020a4000280403500050080010d14cb10803c06675800c4314c1003c808005cf1a26c080fc076828005a0807f4b0135d480a608000a37a140880665e0ecc0026080026900a73080640800dc902d8e8800c08024d9001470808008037d50005f08126080037703f0748030,
  0x829b390000b480187b5f940162085b78002a267b0400120800409052110800208bceeb00001480902e32440024071f84001e4e8428003603feb403580843aef00003c835a3844980036486a14005a08040a90003d8806608072cd01b2ac80080bb0c4001c0fb7fc00020800709004a0080a208000f19482a4802e0538e0000ea4d964004003c63c00aa080006b02989080541a1da8001e080193102492c8016080009d08000e5021d2100540bdd6800140208d00024085be610000588024080016f035c00804e0822e1700034c8066080023309ee5882100804a8f005ea88456155a9401740801acf12bac4801208001af0315408004022758008a01bef400a80675cc00240e4c840032230b8800407ebcb8000c0801b83097d1080680801d2300094080360801f85038bb4800408070c3000324808408000a30169d4809608273c7000588801a,
  0x642a000a00800aab002e20802c61dea8003604a35c00169d72500038a36c4000c0080006107c940822606321c0426079d58004a45d07c0016080563f0003488162342d8c010890e334000210eeb000ae044e84000608030fd03c3e88016baa9ec0002080013708002f907bd59003606da14004202d308006c0800b930c5590800a08026cb0192cc800c081f0d5000144800e08112eb000958808408abf0d0000a080180800dab004030807c08001c91fe048802c048460003010ec800064080010703e7d880146e0230019c18907803a40802cb300065080e422164802c4080048b88c3408016080a75900609c804208000492120108020050b90001c27cbb8001e080033759fb448042080019900a96880180992b8005c61c6f0000402c988004a01fe04003c036ddc0036080033d00781080fa09156c0030,
  0x8430150001ac8010080d9f1002cdc80540687fc0006085b6af0000488006087ffc00060800397032be0804e0ae1a4000605f8f80014b6b0f0003a0381b400b60fc0b0001e1bb8dc00ee6204780032099d8c100001c801c08006b92c9fac803c080199911117480369595c8002c0a1140002a08013490a86c48028030e1c001e0a42e00044082961100015880240800a9716b790801208020a100ed748346a9e2a0004e0801933009f8484dc08006110569d4800a084ff810000a88006080289f00ff24806802db84012422b9cc016e08002a1415758801e0800de70025bc802610001330dbd70802208b71c000208084f7001178802408022a30024e08016081b34004e08000c501b468800c080013d035b808038cc67900006058c7c00240804d270046b4801e0803bad00118080223a509c0006082dc190000f0800e0c6858f0000048006779a980054,
  0x802be7003c30804208008ef00804c80487d510400b40800ddb001554829c0801bf700519483ac0826777000f0c800c447924002c080069d03dc9c8012c022100010080049315c5d0803630150c00200801459004a84806c082dbfb0000ec820401fffc01da4df6900028080060700cf008014087de37000058801c0801003074d60806608042910076ec80200a94bc0006080014b0850e8801e08008ad02a4548016023d6000f0082df59000540802a08029ed0247bc807408007b50143d4804608055f3001338808c0dade0004e02f50c0022a7088000508119a0006608000c50283548076080064700b208801e0802cff008b8c8006080a1ad000c6080060f0c9c0096099354f00001880bc0e3750004817d560002e41da5c00300800b29443ba480420343e000f80800e7d02b63080f60801feb00497c82ca0813b6d000130811808007c9014c408320080042700a580800c080283f006ed8804e,
  0x802d9d013494804808043e70006b480320a142b3000010800a080013d00f63c8086096fb0009601a4bc0066031e9800900b9c98004c0809fc700078080bcc94b0800220410c4000209a7c000540801f800700803a7900205880cc0800805104b2080925f927c012008009c7168bd48130031a0400780801c13004f2c80020801aad0023f8805a12994400220804bd9001a7080d4d15bc800cad1f61c0006625338002a023c1c0050080481900ba7c830c0803fd302d67c810c080050b2bf08c80c2b60200003ccb9f78011a08002330ce00c801c0851d2d000174800c080134500135c8006219648006ec1b9d400b8b0153400420839edd00007880f0080364f01d448802a0807e2b0103d4800808143cb000104801208002cf0764c08042084074d00005c80100813451001f2c80180a4244002c073ea4000418dee40012d72788000c,
  0x80158305db008082080016702265c801208051350258d8803e0c60385000004801043c1dc001e0802047022b00800e341af4034e0801cf3001e288054081792900266081f208009f500916c847404e07c004603f6a8000608110bd001614800c082d81d000744803c08031ff000a8c802a080475d00eaa8800c0933c0000e12427c001608071f5000f78803622bef4001ed78d10005a70b4ec003801e44c000ac25998001408002810b3fb0801201e52c001808733f9000044800a4073e800385ed3080010dbfbe8001a080038f039d6480b20805789001b608078280fb0005a0800e59005f1c807e080433300084080120805b87000eac80ba0800329380c588014080064d01460080281a83b0003e0801ff300b054804608199cf000528808c080386f0007d0801c080163300127880ba08105830001d4803808245b9000154811808009eb30582c82fa761e50015e0ac46c0028,
  0x75e8d80078089a07b0000288004084e99b000120802cb2875800827681140050038954020e0806e3b002ad882360612ec0294080575f0002bc81440813c7f0009a4801e0278f00022309e9400240e403c003808022730049fc8018080134302f72c802808086d7001b9c80305454b400061f8ac8003c080015109a4d08018080ff7f000f608014087cad500005880dc08015c50010808032080c9df001e348052080007f080008b371869001808022390126a8800e0800223080049d00a5ed0006080b69f0027e0802e089db7300006c80060ade08004e6a5b4c008c2e85d4028e088594300005883460800377005b2c80bc080413f03f49c800a08008c37db17080060f6bdc00320771e002522b192400040807163003b0480420bf67000c808050d50004a080280801127061dd0808c2b596800180801021031798802e080a0df000444800c0879a510000b4800e088bf9d000068800408001c913c2908038,
  0x81fb910001e88190080cea7002d488144333f3000f29823f40178080926b000e4c800c7507bc02900825d810002848064080008b0800281068245005c0439f400040238a4008008006df003ba4808a063998000c57f5900016080031d0063b48044080643900b47c801c05e4ac0014444b5c001c08009350f5ff4803208001150800409014d81000c45b618002a17faa4001c0ec96400540eac84003208022910009d08286088572700012c815c092dbeb00002483ea1996c8003e8227dc00341753ec00120eca30021c08064c9000a68802a08013f3000eac80920803631006b808004080fc73000498805008000671f25d880047b8370001e0801db3108d2c8002a1eff00048080134f01c300803c1faee80016145a34000e0801b91001fc0801e0bc5485000004807e03a4d8004e69197c003cad15bc001614a6a8003203f7f40006,
  0x80009d0558fc805a0eef9801b808004933bb6b8855803c248000408001854b4200803857f9d000166c02640020bc96ec000c3cff5c001c080008908001eb01a065000c2b6b8400720809f890015a880140419f0000c9f9a4800280800223151968803c0803ffd000a50802608d9f400d20800151080024b016e210004048768004e0802acd03bc7c80c00c6f3c0024080b44300054c80140c6fc9d00000480220801d53000e2880600802653016d888036080035b007464802408296ed000954804a022000023813b4b00068080097700434085da41378400200800d8b5b3e0480900800a9f014bc480162e3380002c080026b0069388004081241b0044a0806e435fa400a202b700000a01d844002a0810fb500082880128e35b40012080006108002bd0299710074028d0800300297f80030a08458008e079d1c000c16ca04008a08007132728e08164,
  0x80103d003e18804e2800005b3c6e4801c03f3fc0096052ed8010e080016108ebb4803c08021b5039e4c80d4084f49b0001cc8094080014b02ac6c8164186ee401620803d9d01b66881b0080166900bb5880700c50b8002608422a50003d4807c0801ab91b5c948032081485d000bf08186080471704936480be0800eb919027880cc0800a97048ab080780807a05004980802a4b279c0036080004308000475ee541000e02b9040004080060d5ae28c802608007bb004b50807c0801b4f0981a8802c30b00000fcc60d1802b0039ca802e80802a13069228800c04b240003808001330800185085d91008427bc980006080da05002fa48052080077303af988020023038003c0800d2b002420801608000e9026c34800eacb5c800060cd25c0018080082906ac1c802e080ec2900450080680801835008fb080420815cb9002d34805e08002772cf0d080021c5fac007808000e331720c80d04c8cfc001e081164100036080a2,
  0x8000c70277a4802a0800065080017b041b51002608107b7000424804608005091a731880080808b910005f88006080337f000afc800608001670b0b308016033a1400d4080534100287c801c119c7c00080294dc002a1790c000a624bf3401ec08001df080021d07b71500121cafb8013808004552eeca880200592a80670080042701fc98801408000c510964080340800dd3012858801a08915a300001c8046027be8001e08043a9023fc4802c051854002a08115d90016f080240800c610b6648800c08006fb7b29308012080028d0119a4801e085f11700005080280475e0009809b4e8f000010800c1ca1580072442aec001e084de51000038800a084588d0000e4800608034af005fe880120251dc003e066e9800064241a400a201ed18001008018b90127f8805408002b303306080740ad52e70000088018116ba8001008813050000488086080642100091c8030058e9400120326c80018,
  0x80085100e184802402ed4c000c0812a73002784802aceead0002601f27400960800dff0015288184600630022408040bd01f52880ac1cad90002c023408002403aed0005a08001fd0426bc8058549324002008016af0c7c7c806c08001f76d5e8c83220a8930001e08000f1055e248048406a7c002a08219b50001b08062080665b0005ec80dc080025181075c80120849a870000f0803654a49400c8080080f0023ec80a008038dd00090c8038080102b01cf84804809192c700001c802e080c917008b68803e080a9df0013c4801e5dbba00012972e140010041cc4003801dd1c018a08000c508000e301747901a408008e103c570819e2f892c033e08a83d3000058802a0ca2ec00f00805da901d2048046a73c580020080d261004198801c0ce9a000200801529042aa0801008ae3130000c0800c0801cf915e118802608075fb00068c80660800e09016490800a0afc44003c,
  0x8000b3072a20823008000b51b8fc083e409b6f8008402689000342ff0e80026083ceef00006480a00800107012da480a40e3af4001c1b848400203b8a1400060800935051770800408002cf211788803c080153d004110807e353784002a42b9a0006c01a0b800900800dab04a14880080a26709000008806608110690001fc806a0b2bd800a402309000be080565d003abc80562e1dc803369f19b401de08030010196e080c6106e0c00180a412af00000c800c080a6f70008c480420800059198f48802056c348003402c0a000309204c000da08020ed00706c809408016eb068fac811a0804d050022b080542d0d3800805516480006088514000609bb10007808005030beb8080187ce1f0004608076c3007cd4809851a5f400360800be9041888822e0826f8700021483701f9f5c00440ff53c000408001cd28884c803c,
  0x801e490c7508802208127fd000504806e094cdf7000038800a02580c001e1416d800565357e4001839979c004660e4c0008408036e3000ca88018082e967000768801ec521f4003c0390b4000e089ed1700005880600825dc9000068806a09d56c0066080082915e50880200810a830002c8803608018d702a374802e270ed000440aa2e80006097b2c008808017b3217aac80060800ef94ad4e080200800a99009aa08082065184008a080756b00043883fc082ae390000f082d80808f3f002fe0816c04c5a8006c31b87000020803055007f3480660801d530017e0800a0800655036684800e0de47000ba081321f003adc805e059940001a080032b0815a480060800257416e00801c02fce8001e080002f0886ec805a6551b8005c0803229003f208040c58020001a7d99fc005437e364003072e51c0016080011b06bec8809e17f30c01ae,
  0x8479d10004bc806208005a701f7008034080022d0fbef88030080cc190011e8802a0805d5b015ef4800e08025cd0b8928802a0800c0b00a564807808011fb24e80c803678b0c8001808985c3000038801e1cf924003658ea400006080015b02a4ac80880800e9b00264c8036029238000e080039700760484f6930ed000ba081190b002664800c080037703177c805a08008596a3290801e0801849067e6c80084e4b1400180801147139f1c8012080003b0800043041c3101061e273c012c080052702b02c80d405bf94006008021fb00088480d62265d800d869f348001e7f6944001408009d900bc0c80180804937001364809c8af3f400540800293009f6480183a5ba4006407ce54001a05f248001e1ecaac0072771248007203d94c0006083c0800100406f8002c0800125025b808010094da001fa069514046028f62c002639c1600024,
  0x80eb31002e68801808002650a17a880fe325094002e08007f705b56080b40bd828003807eb080052086788f0000cc80aa3d4170001e080244d000704808817d204007403ffc40046103e30001a0800f0d2f704c804008001010375548060600cfc000e0801c4b1bdac0827a54039c01aa03bce80306059bbc0006084b9850001208008080010d01361080247826c800240800665006d40803c08012b9064448806008030230035988304072c00003202ccb4008e040c80000e43854400721aeb80002e85e9e4002c3381c4003008008c30241e480660afe20000a25acdc008a08019db01b73880500825caf000488803c5370a0004807a7d0002a9d205c002808069c5001b54807408010a31714fc8058080143318b574802c080ae6b0003a48196084ed000180928e001a411908803c241ef6c0028,
  0x801241011dc0808601bc7c008e04a8f801b6081242d00011480e0b6d6740154080009d080011521b7fd0042080636d0015c080180802db300ebb0803e0805e0d001fac809401e7a40020039c5c000601f9a0005e080025f0117b480fe795b18003c08003056161508042c8e8d400060801727004ba080dc08005cf01114880c008008ad0d0c08816408041ef00086083b8080040903db308072095061300000c80c2082b79300008880180c1b08001e080c41f0063d4806a080032b08003d100abd9007e0804fdb002304821c42159c007208049df008fd0804a081cf8d0000ac8030d45d8c0028306aec00020843b8002a02244400180800727080097100218d002401d92c009a08000c5080011b0e500900180810ca90013f880c8080420702fb888058282648009e08031450037048082080033d006cd8805abb42a400060417d800261edbdc05080639fc002c083398b00032c801c0800bdd01d7848012,
  0x80079f02735480e00800095041a04811e08008dba3272080022158f4007808002e37236ac800c08511310000bc810208032f90099708078080035f0051e080e455b4b802b60802a6b00080480380cb42c001608005290287d0806808050b70052c0806a2800005d623fc800c08008719f8d9c82e208000b3294a50801e0800c839a610480140b9b7c002a08003d108004930066e900240b3d700018daea60006c08036bb00b4288016080035927288c8150080011b0ad10c81fe89fdc0004a080227502b1b480120805c4d0012988036036494003c0806377000c74801e0800e09017de88046024fb400060801da700159080200800977002ed082641af908009c08001d30381d0804608036370017348002080002bad828080b20800d850195b480021e24c8001209b1da100001480c00a153401b608026f5000f2880785517e8000402a930001802f220001403e8b8002e080047f1e842480f6080010f08005cb022dd10018,
  0x80315d0048a8800208447070003bc803c11907400881845540050024dac00d6080962f0048008042057d2c0002027178003a480924008408002ab0198fc80a26456a80008080092b00494880183e1e6800240800cf7019a50805453fcf80036080ed110027dc807c08afda1000054803c7931ac00320800cb50b514880b408000892d00e08064083fcb50001088008892ee8000a080746b00846c800c08077710002f4806e9a76000058080082300573081760802fdd00056c8162042ce003660562f4014a0800425be57408060080f871002380803a081f86100008480300806869006b1c801808c5573000054801817e23c00c03442d400320807d9f004088803403d200006c08001af0ea588804e020d540018080fd0d0035048026080094f020710805e03d14c007e081059d0019c880a81f456800320c1776d000004802a0802135011cb08004075c180036,
  0x5045002e0080c91900039080502067d0002a09950fb000014804e08f5a89000020806408000c5080017b040579001e080026500bc0480180207cc003001b4a401a60818f2f00020080601bc340001ed7abec006a08008f914b0b08024b7ff48010e080250101730482a808004fd005c4480460800167133cb0801e0802af1054a748066398b380024b98e60002a080398b0059c480140804969006a7c8040c6578400360802f4d007b18804a7f35ac000a0322b002001abc30001e856ea400760925c8011406174000fc08000490bba588014081833b001d60803c7988a800580801ab10762a880180802bf3040f6880500801169005df880120ffcbc004e0dc0b800165890bc002008df34004202e958000608019fd00915480e2080ca9f000ca8806e01d36c001802872c014e0cba0001fa0677d404de080035b0800883005551003c,
  0x39667c0076080d943000240800608001c909aaac801e08001fd09d4e8805c01b1c000b8025fb0003c0808369016c08801808001cd0419588006c816540006023910000877320000521525d4004ec74f4000203aa980004e607c0400546851d4002a08001eb008a8880a008003550800419008d7900080800a6172ec1880420800d033a051c803408069e500648c8072080429d0007c88056195cbc00660800bdd0773908120080010117dd1082b00835ce700009080ec0800d010541a8816c08003a9013e0080500983200070080001f093a808048081aa8f000cf080260804751000f6480902da814000a080e203004cb08044d3f168001623a054003640a490006020000073de63080e68b558c01667a134800064dd54c0086080009508001b10505610082080037305865c80020801b91005068801c0800b930025e080960800cbb003654803808071cb0004f48078080ca9d003bb48072,
  0x8000670800233026eb100b00b3f9000a06714f000541b2748005603bb9c0058081caf900057c80020800ec3003038807601eeac001408011a50084dc80b20800b470d0c50802608053ab00692c80ac29a32400fc080003511e10484f208dc42f000030800e10acec0024a770d4001e113650006a08c02f3000024800808fefc00ca810e580026022694006a02047801f4080063d00fdf0800408006bb011448802a24ecf4005a0800025145200801a06ca0c00220800ed50065588038c6a2280040080029308003a100739900140221b00012081e2050001348030080460100751c80120800097080033d0198b9001808057d3000458804e08556e70002bc808a080147128001880a6080037100aca4803c080229100ad9480300804f6d00159c8012104fa000261492e40054acf90c017e080033b1f299081ca080af6d004b4c824c08005fbdce07480520800425b5c320801e9fb1b4023c,
  0x800685004c0480d608004cd0035a080064ede3c00180817a13000114803c684f3c0092080139d004498801808010fd041fd8816e0f413c003a080cab500085880245ad5000006cebe54001e0e7018004e080064d6b5374801a0801d4b0060f885c408dd60000a01fc5c00e008032c9019fe4809a05653800729ae834003c08009ad0316a4801e0800abd542940801408001150800283026019000608024bb067de4801008002dd0138fc80860bc9e00132d2736c00060801ee307d0f080280817995000960800c0800d21064db88060080051500e5f880480801ead02c80880300801915148ed88054081b385000090817a080098f021f84806e0800e175efba0800c08004ff01aa9880be080155f0eb524807408001bb009a5481540523a401b8025b8c001808047390008cc805208001bb0578588086086182b000044811808002e70070ec81880b3b3c00483c4304001e1b3d60006402d0d80024,
  0x1b22c80018028128003004daa8001228f0bc0078203e8c001e080049d019f08800c080015d00c8a0802ca6287800220232d4001a0fee90001c0248e80014d3c270003c080594d00b438801c068880002a0656ac00140a40a4001c080009d01c1c48072080079d1082e8807e080392f00bff480e401f71c007202784000a8088bb6d0000f0803c338088003c08000d3027600800e0805e2700032c80280802dc50066cc80380778e40046080015108004930133f90002080c13700086c84da0801bd700f560807e08012b30aa6a48174d3f53402a00800295957c8c80222a62e80024080137b00201080720800a131254b480242c5194003808004bd00350c800a0a488000120800209009a8c8042052f680030080030500dd8880620800139082eec80520bee30000615690c003208486290000e0800c08086d100c8c8801c08032770055b08002,
  0x80518f01d5a4806edd7d880022080032b02b98c8078080149f0b082c800208000a397f00080880801c4b0609f0801401d128001c080bfdd003150800e0608fc005202d6f000320801b550010ac8042a689980190519528032c0219b00300525a3000280800fb30169e080300800061080016f051fc1002c87731800a05559a8001e0801b23007374803c04433400380800a750a525480962a3778008208007ed005d3c802cbdfcd4002815af14000c08002f906294c80128813d0002409708d500001880060f9f54006808009770125ec802a08058a30024b8803a08232c700018c807202c7600020082169d0003a0800615dcf400461c73e800543605a000121c071c001418b324007624d6c800620813553001444849847a74c010e08046d500a2e8835a08026d5065524804c080e1350002c48036026b2000084c2bb0001c,
  0x6c06300032105b14000a85da48002c122c20001602d9fc007e08003f51502e8800c09a26001c40229a800180802363055aa880220d953c003208022250a54c08030089f9190000a0805403fe180586080f2b1000bc481ee08001cf00cf50803c0d89e80024080038b73ecd0803408209cf0003488026081f93d00007c8016022650008c08031ff000fc88040080434f02e758802c023fc000b8023490005008003fd01331080160800dbd0019d4804e0804453000f18800c37bb70001270dc04000808002bd6f809c80220805297012108808c0802b3300074080401fbcc000481cb510003e0806f830019c4800a0802f0906ace080840b206800320865fc009c080fe05005a8c81c005bd34032c0800c61010874823208143e100024081ac0804a230089f8803609045cf0000448018080028d00f68c801809322c00100831ee900048c80a250bab80012,
  0x80b9ef003ee481240801a0300714c8386d571b0022c5e24c8005408000675ec2f080540866af70000a8800e0800ac10020b4801e08016150f1490801608004c70054b4802c0801d7105f57c80280829dd100006c8002080017b143a988048080015d080016108cb290034080786d0060c080780802cdb00141080a80823a0d000480801408106d90008d8802e080489703d80c8002200738000c08020470c8360803a06938400e44328340024357a5c00620800c73096b48803008026c3002a588012063b9c0054d7b3dc00120803fdd028ac8801c08106070018f0800e08001df0eb22c808a08005cb1a7ca080780e2db000841878e802c801c39805280800c07046428807e080010f018eac8014022b64003602a718004c0484e0001e02b05c000802b114000a094380000e05d4fc004208078790003a0802210db44001407f0fc004e08006f108009f7002199006405d7500030,
  0x8046c900033c80300800a390dca3480421220b80054b92ef00008080004708000a70ae741000a04c3ec00f00842bcf00003c820c71f47c009a080006706a080808627907c0094a1fd24003601a760016808000e908000fb010a71006e2925dc010808031c7001bc4805a08034f1002270805e3d8abc007e0204d800022000005550a8c8004080025700840c801a08004a909ca18805208001af033dd480bc0800071080068302b305013e0801e7104b9208586080064105793c80240657b400061ae980001e080160f0f0bac803808003f107ab8480186f74fc004608044d7000dc8808c0800277122800807605dd14020a080032b01f5008014080c4610033c880ba081a66b0005b480160801307007428801408024cd00b150802e716b2c002c01e2a4007666b2500008080a603005120802a080d50d00017c81120800137084c78800619440c003e080007f0677608006080011500e05c80481c76a400f0,
  0x80008960cc148012036868001608011fb001e3c809015954c001801c3bc002a08000b50205f8805420a450005a48d8e400ce080024106de208418067650001e08106910020648182080110b0abdf082c4081a69f0006c8805a08c2387000074801209781000040822480068080013904cd4880540801a2d0556108046080e791004cec801208000fb080017f247f210008075110000a0801b7313ce8480844fcf2c0044080061f00335c80280800f5301cfbc807233397800c008001fd00718880c66d07c4006008005771216d480980216c40082180001153ca7880023351ec007e0800b5102fa288016080040f005fdc813a0a6a980252042b0c0088653d84001a0805b2b012a70810c628e18011c061f6000d808009893368b080e8081fbfb00096080020c2f5401b01712440006024e50003a0c4bfc006008002a500b94c80aa08009ad05b4488046,
  0x8036070045288024046870000c08001cf0800371022599001e08011d10017e48028a59fe4006203ad6800280351d8001e1e738c005008242b700125c803a3130c8000608010fd0a2b6480141b8d740054024094001e08007db016570800c031fd80072080388f00683c80180804f63000e2c800aa09c500014023e58002a08001af00f2bc8012080059f00c6b0803c080013732c52880820812c95001a3480180914dc00b008039a7064e7c802a56e910001208a5df1000034810608119e90041a0804a1c5ddc00a6080015b01fe008296069f0403fc08010e7045fd480fa13159801220804fdb000d248016080076101a328801a080264b00409c802210000c76bc400800e01e9dc000a09f4b0000688e5ac00080471ec00dc09a2b40020080155f00133c800a082d139000228804405e1e0002a049d5c00220803cd101519880364f461c0008,
  0x80a59700d3ec801403979400907b0f4400e8080001708002570a5ce500140800b89011b8480ae081698700146080c464c3c8002c0808baf004b40801c7bfcd800800d9468001608a5c7d00006c8012dd0fb800660802e5702064c81a00873c4059a08001c103750880b204f2cc000e0800c6d0b8b98801c77dcc000440800ceb0014c8801c02d4800006080bc830065948008047c54001c08000d3080010d4c65e500620808f4b007f18805a1213ac0028d23c6c007205ce80003c13fa580038024b68002408372110000d080106f18f0004e056904002a2c31c000e40800025080035523dcd900320815aab0007dc8132c774b0000617ddc4001c0efe74003203624800dc080283d001530801ab17cfc000a08009850233b880ba080045d02aabc822890db9c006608001b7209448859a0800a6121bd0c805c09f1b4008208000c1080015108b1290068,
  0x803e65018ed48028080040700adac802655cb68000c08000f115b300818602669c000408003d73369fc803c0803e1100a6ec804e0e2818002a08041150007ec8120070f14005cb4739c01a27baed801d66b2834033016ab940016080247f000c308054080e9030002e88050a8e70800040801727242640802008017332ca38080900800a63207ee08010080118100fb40803007f02000c208028c100058480164e7c50008008000a3080590806a080024b012edc80068effb0000e08018430ff1ac80040d6584004803012c00140c1d0c0030029b3c008401d64402e2024d48022674292c0326080648d0022d080e254f68400069e50200018080020b0d533080600899c830000f080987ccc40006a08080ab00138c800c16a88c003c08001f3030ffc801401a9b4000c04db24005a0813caf000aa8801008002ab1545188006,
  0x67599c04c80806085003864803c080127d1db55480120812ac7000258805c1039a0003c0d5d48003a0801c5500648c80440803f59009f2c800601df20005a088786f0000bc80420800f4d013808803c13547000460800095a1aedc801e08003a90373988002083659b0003c480301007840016080154900139880081527280126080011501a72cc0100800125037cbc80f219adb80052080010f79b264800e08030d7006118802a2ab444003620b5080004086200300003080200847587000050802a081846f0000bc803c086c39100016c80c608002c509ae9880960819b8f0007e4805a0800b6502eec8803407e930004893db00007408d9c8010203d4e4011808008bf2c9f4c81580800d3d35ef04821c04c9c4024c0a648c00120823065000ac0803608000ad058724801c03726c002a080b37d004548806c0800017220a108012080043f00cccc80f6080127909b7608042043d640014,
  0x9d2c48001e08010bb0b2e848002571268001c0342c0003808037f3004f3080468f2554003808001bb128f248046080877f0001f8809e081c71b000904801e08002c5009730801604da9c003802ab0c00301658d400ae03a7180052107c340090024b04003e080ffa700020880a0081c36900070880e420f310007e080049d011ab4809e080032b9ee028826e0b96c400080cd04cb00000480760800fad00b9a0835c0815ad90002a881f24bfa6c007c3d092c00269e0fc0001c080349d0048488032080206300075480102bbbac0018080ed2f001344800e080c0d30016e880100829de30000a880ae0f066c00080833f6500008c803c099162f000014803a2b11c0006619e72c009e08302f9000188804c080085f007f2080bc4e2878003a1cf2b4000208014a10223f0807008c8407000090803808003ad25d960806608009f7024c148028b304b40240,
  0x36743c05f8080120d0062dc800c0341ac005c07ab94002adac0b0001c,
]

theorem S0 : RSFrame.seg 52999960000000 52999960998854 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400014004004100004010404014010000000404100500504014014014100400000400014400104500010010500104000414041051544115055051411411511414555551551555555555514555555415555455555555555555454555555455555554555555555555414515555555555455555555551555555555555555555455555551455455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999959991808 0x0 D0 7650 = true := by decide +kernel

theorem F : RSFrame.finOK 52999960000000 52999961000000 52999960998854 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400014004004100004010404014010000000404100500504014014014100400000400014400104500010010500104000414041051544115055051411411511414555551551555555555514555555415555455555555555555454555555455555554555555555555414515555555555455555555551555555555555555555455555551455455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999960 * 1000000 ≤ n → n < 52999961 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999960000000 52999959991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999960 <= b) (hhi : b < 52999961) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999960 52999961 RSData.cov b hb hlo hhi
