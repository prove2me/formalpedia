-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.lemma_1_2_4_p02
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-08T22:42:17.636957+00:00
-- url     : https://prove2.me/submissions/8b6ebbcf-c7bd-4589-be55-c87022e5c19c

import Definitions.hex_0b.hex_c8.Def_RNotes_P2M_PartI_lemma_1_2_4_p01_aux
import Definitions.hex_26.hex_86.Def_RNotes_PartI_Chapter01_ThirdIdentityTheta
import Definitions.hex_3f.hex_77.Def_RNotes_Foundation_FiniteAnalyticQPochhammer
import Definitions.hex_84.hex_1c.Def_RamanujanLostNotebook_PartI_shared_eulerF
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_18.hex_45.Def_RamanujanLostNotebook_PartI_shared_ramanujanTheta
import Mathlib

section

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.lemma_1_2_4_p01`

Title: Prime theta product, nonzero sum of exponents.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 1, Lemma 1.2.4, p. 14, eq. (1.2.7), first case.
Follows from: only in part, from `RNotes.PartI.Chapter01.ThirdIdentityTheta.thetaProduct_nonzero`. Only the case p=5, (j,k)=(1,2) (s=3) of Lemma 1.2.4 is proved, in the arguments -a,-b and denominator-cleared; confidence high that this is exactly that special case. The theta-ratio/primitive-root general-p statement is not in rnote (the file's docstring cites Lemma 1.2.4 and eq. (1.2.20)). A further specialization `thetaProduct` in the same file is the (a,b)=(r, lambda
r^2) form.
Difference: rnote covers only `p = 5`, `(j, k) = (1, 2)`, `s = 3`; the node is for every odd prime `p` and general `j, k` with `p ∤ j + k`
Difference: rnote's `thetaProduct_nonzero z a b hz ...` takes a primitive 5th root `z`, uses parameters `-a, -b` (so the node's `a, b` are rnote's `-a, -b`: node `θ(a^4 b^3, a b^2)` is rnote `θ(-b*(ab), -a*(ab)^3)`), and `a ≠ 0`, `b ≠ 0`, `‖a*b‖ < 1`; the node needs only `‖a b‖ < 1`
Difference: rnote is denominator-cleared: `θ(-(b^5 s^5), -(a^5 s^15)) * ∏ = θ(-a^5, -b^5) * θ(-b s, -a s^3)^5` with `s = a b`; the node divides by `θ(a^{p(s+1)} b^{ps}, ...)` under the hypothesis `hden ≠ 0`
Difference: node product `∏ n ∈ Finset.Icc 1 5` of `exp(2πi/5)^(n j)`-rotations versus rnote `∏ j : Fin 5` of `z^j`-rotations (same set of rotations), with `z` any primitive 5th root
-/
namespace RamanujanLostNotebook.PartI

open RNotes hiding ramanujanTheta
open scoped BigOperators

/-- The exponent of a primitive `p`-th root of unity can be reduced modulo `p`. -/
lemma zeta_zpow_mod (ζ : ℂ) (p : ℕ) (hp : 0 < p) (hζ : IsPrimitiveRoot ζ p)
    (j : ℤ) (n : ℕ) :
    ζ ^ (j * (n : ℤ)) = ζ ^ (((j % (p : ℤ)).toNat * n : ℕ) : ℤ) := by
  have hζ0 : ζ ≠ 0 := hζ.ne_zero hp.ne'
  have hjp : (((j % (p : ℤ)).toNat : ℤ)) = j % (p : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hp.ne'))
  have hdiv : (p : ℤ) ∣ (j * (n : ℤ)) - (((j % (p : ℤ)).toNat * n : ℕ) : ℤ) := by
    rw [Nat.cast_mul, hjp]
    refine ⟨(j / (p : ℤ)) * (n : ℤ), ?_⟩
    have hdecomp : j = j % (p : ℤ) + (p : ℤ) * (j / (p : ℤ)) :=
      (Int.emod_add_mul_ediv j (p : ℤ)).symm
    nth_rewrite 1 [hdecomp]
    ring
  have hz : ζ ^ ((j * (n : ℤ)) - (((j % (p : ℤ)).toNat * n : ℕ) : ℤ)) = 1 :=
    (hζ.zpow_eq_one_iff_dvd _).mpr hdiv
  rw [zpow_sub₀ hζ0] at hz
  exact (div_eq_one_iff_eq (zpow_ne_zero _ hζ0)).mp hz

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
open RNotes hiding ramanujanTheta
open scoped BigOperators
theorem RamanujanLostNotebook.PartI.lemma_1_2_4_p01 (a b : ℂ) (h : ‖a * b‖ < 1) (p : ℕ) (hp : Nat.Prime p) (ho : p % 2 = 1) (j k : ℤ) (hjk : ¬ ((p : ℤ) ∣ j ∧ (p : ℤ) ∣ k)) (hsum : ¬ (p : ℤ) ∣ j + k) (s : ℕ) (hs : s < p) (hsol : (p : ℤ) ∣ (j + k) * (s : ℤ) + j) (hden : ramanujanTheta (a ^ (p * (s + 1)) * b ^ (p * s)) (a ^ (p * (p - s - 1)) * b ^ (p * (p - s))) ≠ 0) :
    ∏ n ∈ Finset.Icc 1 p, ramanujanTheta ((Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (p : ℂ))) ^ (j * (n : ℤ)) * a) ((Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (p : ℂ))) ^ (k * (n : ℤ)) * b) = ramanujanTheta (a ^ (s + 1) * b ^ s) (a ^ (p - s - 1) * b ^ (p - s)) ^ p * ramanujanTheta (a ^ p) (b ^ p) / ramanujanTheta (a ^ (p * (s + 1)) * b ^ (p * s)) (a ^ (p * (p - s - 1)) * b ^ (p * (p - s))) := by
  set ζ : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (p : ℂ)) with hζdef
  have hζ : IsPrimitiveRoot ζ p := by
    rw [hζdef]
    simpa using Complex.isPrimitiveRoot_exp p hp.ne_zero
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  let j' : ℕ := (j % (p : ℤ)).toNat
  let k' : ℕ := (k % (p : ℤ)).toNat
  let D : ℂ := ramanujanTheta (a ^ (p * (s + 1)) * b ^ (p * s))
    (a ^ (p * (p - s - 1)) * b ^ (p * (p - s)))
  have hjp' : j' < p := by
    dsimp [j']
    rw [Int.toNat_lt (Int.emod_nonneg _ hp0)]
    exact Int.emod_lt_of_pos _ (by exact_mod_cast hp.pos)
  have hkp' : k' < p := by
    dsimp [k']
    rw [Int.toNat_lt (Int.emod_nonneg _ hp0)]
    exact Int.emod_lt_of_pos _ (by exact_mod_cast hp.pos)
  have hj_mod : j ≡ (j' : ℤ) [ZMOD p] := by
    dsimp [j', Int.ModEq]
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hp0)]
    exact (Int.emod_emod j (p : ℤ)).symm
  have hk_mod : k ≡ (k' : ℤ) [ZMOD p] := by
    dsimp [k', Int.ModEq]
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hp0)]
    exact (Int.emod_emod k (p : ℤ)).symm
  have hsum_mod : j + k ≡ (j' : ℤ) + (k' : ℤ) [ZMOD p] := hj_mod.add hk_mod
  have hsum' : ¬ p ∣ j' + k' := by
    intro hdvd
    apply hsum
    have h0 : ((j' : ℤ) + (k' : ℤ)) ≡ 0 [ZMOD p] := by
      rw [Int.modEq_zero_iff_dvd]
      exact_mod_cast hdvd
    exact Int.modEq_zero_iff_dvd.mp (hsum_mod.trans h0)
  have hsol_mod : (j + k) * (s : ℤ) + j ≡
      ((j' : ℤ) + (k' : ℤ)) * (s : ℤ) + (j' : ℤ) [ZMOD p] :=
    (hsum_mod.mul (Int.ModEq.rfl : (s : ℤ) ≡ (s : ℤ) [ZMOD p])).add hj_mod
  have hsol' : ((j' + k') * s + j') % p = 0 := by
    have h0 : ((j' : ℤ) + (k' : ℤ)) * (s : ℤ) + (j' : ℤ) ≡ 0 [ZMOD p] :=
      hsol_mod.symm.trans (Int.modEq_zero_iff_dvd.mpr hsol)
    have h1 : (((j' + k') * s + j' : ℕ) : ℤ) ≡ 0 [ZMOD p] := by
      rw [show (((j' + k') * s + j' : ℕ) : ℤ) =
        ((j' : ℤ) + (k' : ℤ)) * (s : ℤ) + (j' : ℤ) by push_cast; ring]
      exact h0
    have h1' : (((j' + k') * s + j' : ℕ) : ℤ) % (p : ℤ) = 0 := by
      simpa [Int.ModEq] using h1
    have h2 : ((((j' + k') * s + j') % p : ℕ) : ℤ) = 0 := by
      rw [Int.natCast_mod]
      exact h1'
    exact_mod_cast h2
  -- The general-prime denominator-cleared identity, instantiated at the residues.
  have hmain := RNotes.P2M.PartI.Lemma124.thetaProduct_general ζ a b p hp ho hζ
    j' k' s hjp' hkp' hsum' hs hsol' h
  -- Reduce the exponents of the product to natural multiples of the residues.
  let G : ℕ → ℂ := fun n => ramanujanTheta (ζ ^ (n * j') * a) (ζ ^ (n * k') * b)
  have hterm : ∀ n : ℕ,
      ramanujanTheta (ζ ^ (j * (n : ℤ)) * a) (ζ ^ (k * (n : ℤ)) * b) = G n := by
    intro n
    have h1 : ζ ^ (j * (n : ℤ)) = ζ ^ (n * j') := by
      rw [zeta_zpow_mod ζ p hp.pos hζ j n]
      simp only [zpow_natCast]
      dsimp only [j']
      congr 1
      exact Nat.mul_comm _ _
    have h2 : ζ ^ (k * (n : ℤ)) = ζ ^ (n * k') := by
      rw [zeta_zpow_mod ζ p hp.pos hζ k n]
      simp only [zpow_natCast]
      dsimp only [k']
      congr 1
      exact Nat.mul_comm _ _
    simp only [G]
    rw [h1, h2]
  have hprod1 : (∏ n ∈ Finset.Icc 1 p,
      ramanujanTheta (ζ ^ (j * (n : ℤ)) * a) (ζ ^ (k * (n : ℤ)) * b)) =
      ∏ n ∈ Finset.Icc 1 p, G n := by
    apply Finset.prod_congr rfl
    intro n hn
    exact hterm n
  have hGper : ∀ n, G (n + p) = G n := by
    intro n
    have h1 : ζ ^ ((n + p) * j') = ζ ^ (n * j') := by
      rw [Nat.add_mul, pow_add]
      rw [show ζ ^ (p * j') = (ζ ^ p) ^ j' by rw [pow_mul]]
      rw [hζ.pow_eq_one, one_pow, mul_one]
    have h2 : ζ ^ ((n + p) * k') = ζ ^ (n * k') := by
      rw [Nat.add_mul, pow_add]
      rw [show ζ ^ (p * k') = (ζ ^ p) ^ k' by rw [pow_mul]]
      rw [hζ.pow_eq_one, one_pow, mul_one]
    simp only [G]
    rw [h1, h2]
  have hIcc : Finset.Icc 1 p = (Finset.range p).image (fun n => n + 1) := by
    rw [← Finset.Ico_add_one_right_eq_Icc, Finset.range_eq_Ico,
      Finset.image_add_right_Ico]
  have hreindex : (∏ n ∈ Finset.Icc 1 p, G n) = ∏ n : Fin p, G n.val := by
    rw [hIcc]
    have hinj : Set.InjOn (fun n : ℕ => n + 1) (Finset.range p) := by
      intro a ha b hb hab
      exact Nat.succ.inj hab
    rw [Finset.prod_image (f := G) (g := fun n : ℕ => n + 1) hinj]
    rw [RNotes.P2M.PartI.Lemma124.prod_range_succ_mod G p hp.pos hGper]
    exact (Fin.prod_univ_eq_prod_range G p).symm
  rw [hprod1, hreindex]
  change (∏ n : Fin p,
      RNotes.ramanujanTheta (ζ ^ (n.val * j') * a) (ζ ^ (n.val * k') * b)) =
      RNotes.ramanujanTheta (a ^ (s + 1) * b ^ s) (a ^ (p - s - 1) * b ^ (p - s)) ^ p *
        RNotes.ramanujanTheta (a ^ p) (b ^ p) /
        RNotes.ramanujanTheta (a ^ (p * (s + 1)) * b ^ (p * s))
          (a ^ (p * (p - s - 1)) * b ^ (p * (p - s)))
  have hden' : RNotes.ramanujanTheta (a ^ (p * (s + 1)) * b ^ (p * s))
      (a ^ (p * (p - s - 1)) * b ^ (p * (p - s))) ≠ 0 := hden
  rw [eq_div_iff_mul_eq hden', hmain]
  ring


end


set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.lemma_1_2_4_p02`

Title: Prime theta product, zero sum of exponents.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 1, Lemma 1.2.4, p. 14, eq. (1.2.7), second case.
Follows from: the general-prime orbit identities in `lemma_1_2_4_p01_aux` (`qpoch_p_orbit`, `theta_eq_thetaProduct_general`) and the exponent reduction in `lemma_1_2_4_p01` (`zeta_zpow_mod`); the zero-sum case is the `p ∣ j+k` branch of the Jacobi triple product.
-/
namespace RamanujanLostNotebook.PartI

open RNotes hiding ramanujanTheta
open RNotes.P2M.PartI.Lemma124
open scoped BigOperators

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
open RNotes hiding ramanujanTheta
open RNotes.P2M.PartI.Lemma124
open scoped BigOperators
theorem solution (a b : ℂ) (h : ‖a * b‖ < 1) (p : ℕ) (hp : Nat.Prime p) (ho : p % 2 = 1) (j k : ℤ) (hjk : ¬ ((p : ℤ) ∣ j ∧ (p : ℤ) ∣ k)) (hsum : (p : ℤ) ∣ j + k) :
    ∏ n ∈ Finset.Icc 1 p, ramanujanTheta ((Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (p : ℂ))) ^ (j * (n : ℤ)) * a) ((Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (p : ℂ))) ^ (k * (n : ℤ)) * b) = eulerF (a * b) ^ p * ramanujanTheta (a ^ p) (b ^ p) / eulerF (a ^ p * b ^ p) := by
  set ζ : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (p : ℂ)) with hζdef
  have hζ : IsPrimitiveRoot ζ p := by
    rw [hζdef]
    simpa using Complex.isPrimitiveRoot_exp p hp.ne_zero
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  let j' : ℕ := (j % (p : ℤ)).toNat
  let k' : ℕ := (k % (p : ℤ)).toNat
  have hjp' : j' < p := by
    dsimp [j']
    rw [Int.toNat_lt (Int.emod_nonneg _ hp0)]
    exact Int.emod_lt_of_pos _ (by exact_mod_cast hp.pos)
  have hkp' : k' < p := by
    dsimp [k']
    rw [Int.toNat_lt (Int.emod_nonneg _ hp0)]
    exact Int.emod_lt_of_pos _ (by exact_mod_cast hp.pos)
  have hj_mod : j ≡ (j' : ℤ) [ZMOD p] := by
    dsimp [j', Int.ModEq]
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hp0)]
    exact (Int.emod_emod j (p : ℤ)).symm
  have hk_mod : k ≡ (k' : ℤ) [ZMOD p] := by
    dsimp [k']
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hp0)]
    exact (Int.emod_emod k (p : ℤ)).symm
  have hsum_mod : j + k ≡ (j' : ℤ) + (k' : ℤ) [ZMOD p] := hj_mod.add hk_mod
  have hsum' : p ∣ j' + k' := by
    have h1 : ((j' : ℤ) + (k' : ℤ)) ≡ 0 [ZMOD p] :=
      hsum_mod.symm.trans (Int.modEq_zero_iff_dvd.mpr hsum)
    have h2 : (p : ℤ) ∣ ((j' : ℤ) + (k' : ℤ)) := Int.modEq_zero_iff_dvd.mp h1
    have h3 : (p : ℤ) ∣ ((j' + k' : ℕ) : ℤ) := by
      rw [Nat.cast_add]
      exact h2
    exact_mod_cast h3
  have hjk' : ¬ (p ∣ j' ∧ p ∣ k') := by
    rintro ⟨hdj, hdk⟩
    apply hjk
    constructor
    · have h1 : (j' : ℤ) ≡ 0 [ZMOD p] :=
        Int.modEq_zero_iff_dvd.mpr (by exact_mod_cast hdj)
      exact Int.modEq_zero_iff_dvd.mp (hj_mod.trans h1)
    · have h2 : (k' : ℤ) ≡ 0 [ZMOD p] :=
        Int.modEq_zero_iff_dvd.mpr (by exact_mod_cast hdk)
      exact Int.modEq_zero_iff_dvd.mp (hk_mod.trans h2)
  have hjdvd : ¬ p ∣ j' := by
    intro hdj
    have hsub : p ∣ (j' + k') - j' := Nat.dvd_sub hsum' hdj
    have hk' : p ∣ k' := by rwa [Nat.add_sub_cancel_left] at hsub
    exact hjk' ⟨hdj, hk'⟩
  have hkdvd : ¬ p ∣ k' := by
    intro hdk
    have hsub : p ∣ (j' + k') - k' := Nat.dvd_sub hsum' hdk
    have hj' : p ∣ j' := by rwa [Nat.add_sub_cancel_right] at hsub
    exact hjk' ⟨hj', hdk⟩
  have hodd : Odd p := Nat.odd_iff.mpr ho
  -- Reduce the product to the residues and reindex to `Fin p`.
  let G : ℕ → ℂ := fun n => ramanujanTheta (ζ ^ (n * j') * a) (ζ ^ (n * k') * b)
  have hterm : ∀ n : ℕ,
      ramanujanTheta (ζ ^ (j * (n : ℤ)) * a) (ζ ^ (k * (n : ℤ)) * b) = G n := by
    intro n
    have h1 : ζ ^ (j * (n : ℤ)) = ζ ^ (n * j') := by
      rw [zeta_zpow_mod ζ p hp.pos hζ j n]
      simp only [zpow_natCast]
      dsimp only [j']
      congr 1
      exact Nat.mul_comm _ _
    have h2 : ζ ^ (k * (n : ℤ)) = ζ ^ (n * k') := by
      rw [zeta_zpow_mod ζ p hp.pos hζ k n]
      simp only [zpow_natCast]
      dsimp only [k']
      congr 1
      exact Nat.mul_comm _ _
    simp only [G]
    rw [h1, h2]
  have hprod1 : (∏ n ∈ Finset.Icc 1 p,
      ramanujanTheta (ζ ^ (j * (n : ℤ)) * a) (ζ ^ (k * (n : ℤ)) * b)) =
      ∏ n ∈ Finset.Icc 1 p, G n := by
    apply Finset.prod_congr rfl
    intro n hn
    exact hterm n
  have hGper : ∀ n, G (n + p) = G n := by
    intro n
    have h1 : ζ ^ ((n + p) * j') = ζ ^ (n * j') := by
      rw [Nat.add_mul, pow_add]
      rw [show ζ ^ (p * j') = (ζ ^ p) ^ j' by rw [pow_mul]]
      rw [hζ.pow_eq_one, one_pow, mul_one]
    have h2 : ζ ^ ((n + p) * k') = ζ ^ (n * k') := by
      rw [Nat.add_mul, pow_add]
      rw [show ζ ^ (p * k') = (ζ ^ p) ^ k' by rw [pow_mul]]
      rw [hζ.pow_eq_one, one_pow, mul_one]
    simp only [G]
    rw [h1, h2]
  have hIcc : Finset.Icc 1 p = (Finset.range p).image (fun n => n + 1) := by
    rw [← Finset.Ico_add_one_right_eq_Icc, Finset.range_eq_Ico,
      Finset.image_add_right_Ico]
  have hreindex : (∏ n ∈ Finset.Icc 1 p, G n) = ∏ n : Fin p, G n.val := by
    rw [hIcc]
    have hinj : Set.InjOn (fun n : ℕ => n + 1) (Finset.range p) := by
      intro a ha b hb hab
      exact Nat.succ.inj hab
    rw [Finset.prod_image (f := G) (g := fun n : ℕ => n + 1) hinj]
    rw [RNotes.P2M.PartI.Lemma124.prod_range_succ_mod G p hp.pos hGper]
    exact (Fin.prod_univ_eq_prod_range G p).symm
  rw [hprod1, hreindex]
  -- Bridge the node's theta definition to `RNotes.ramanujanTheta` (definitionally equal).
  change (∏ n : Fin p,
      RNotes.ramanujanTheta (ζ ^ (n.val * j') * a) (ζ ^ (n.val * k') * b)) =
      eulerF (a * b) ^ p * RNotes.ramanujanTheta (a ^ p) (b ^ p) /
        eulerF (a ^ p * b ^ p)
  -- The Jacobi triple product, factor by factor.
  let X : Fin p → ℂ := fun n => qPochhammerInfinity (-(ζ ^ (n.val * j') * a)) (a * b)
  let Y : Fin p → ℂ := fun n => qPochhammerInfinity (-(ζ ^ (n.val * k') * b)) (a * b)
  let Z : ℂ := qPochhammerInfinity (a * b) (a * b)
  have hrot (n : Fin p) :
      RNotes.ramanujanTheta (ζ ^ (n.val * j') * a) (ζ ^ (n.val * k') * b) = X n * Y n * Z := by
    have hnorm : ‖(ζ ^ (n.val * j') * a) * (ζ ^ (n.val * k') * b)‖ < 1 := by
      have hz : ‖ζ‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hζ.pow_eq_one hp.pos.ne'
      rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, hz]
      simp only [one_pow, one_mul]
      simpa [norm_mul] using h
    have hbase : (ζ ^ (n.val * j') * a) * (ζ ^ (n.val * k') * b) = a * b := by
      have h1 : ζ ^ (n.val * (j' + k')) = 1 := by
        obtain ⟨t, ht⟩ := dvd_mul_of_dvd_right hsum' n.val
        rw [ht, pow_mul, hζ.pow_eq_one, one_pow]
      calc
        (ζ ^ (n.val * j') * a) * (ζ ^ (n.val * k') * b)
            = (ζ ^ (n.val * j') * ζ ^ (n.val * k')) * (a * b) := by ring
        _ = ζ ^ (n.val * (j' + k')) * (a * b) := by
              rw [show n.val * (j' + k') = n.val * j' + n.val * k' by ring, pow_add]
        _ = a * b := by rw [h1]; ring
    have hθ := theta_eq_thetaProduct_general (ζ ^ (n.val * j') * a) (ζ ^ (n.val * k') * b) hnorm
    rw [hθ, ramanujanThetaProduct, hbase]
  have hprod : (∏ n : Fin p,
      RNotes.ramanujanTheta (ζ ^ (n.val * j') * a) (ζ ^ (n.val * k') * b)) =
      (∏ n : Fin p, X n) * (∏ n : Fin p, Y n) * Z^p := by
    simp_rw [hrot]
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    simp [Finset.prod_const]
  -- The two orbit products.
  have hXprod : (∏ n : Fin p, X n) = qPochhammerInfinity (-a^p) ((a*b)^p) := by
    have hζj : IsPrimitiveRoot (ζ ^ j') p := by
      apply hζ.pow_of_coprime
      exact Nat.Coprime.symm ((hp.coprime_iff_not_dvd).mpr hjdvd)
    have hstep : (∏ n : Fin p, X n) =
        ∏ n ∈ Finset.range p, qPochhammerInfinity ((ζ ^ j')^n * (-a)) (a*b) := by
      rw [Fin.prod_univ_eq_prod_range (fun n => qPochhammerInfinity (-(ζ ^ (n * j') * a)) (a*b)) p]
      apply Finset.prod_congr rfl
      intro n hn
      congr 1
      rw [← pow_mul, Nat.mul_comm]
      ring
    rw [hstep, qpoch_p_orbit (ζ ^ j') (-a) (a*b) p hp.pos hζj h]
    rw [show (-a)^p = -a^p by exact Odd.neg_pow hodd a]
  have hYprod : (∏ n : Fin p, Y n) = qPochhammerInfinity (-b^p) ((a*b)^p) := by
    have hζk : IsPrimitiveRoot (ζ ^ k') p := by
      apply hζ.pow_of_coprime
      exact Nat.Coprime.symm ((hp.coprime_iff_not_dvd).mpr hkdvd)
    have hstep : (∏ n : Fin p, Y n) =
        ∏ n ∈ Finset.range p, qPochhammerInfinity ((ζ ^ k')^n * (-b)) (a*b) := by
      rw [Fin.prod_univ_eq_prod_range (fun n => qPochhammerInfinity (-(ζ ^ (n * k') * b)) (a*b)) p]
      apply Finset.prod_congr rfl
      intro n hn
      congr 1
      rw [← pow_mul, Nat.mul_comm]
      ring
    rw [hstep, qpoch_p_orbit (ζ ^ k') (-b) (a*b) p hp.pos hζk h]
    rw [show (-b)^p = -b^p by exact Odd.neg_pow hodd b]
  -- The right-hand side.
  have hq1 : ‖(a*b)^p‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) h hp.pos.ne'
  have hθp : RNotes.ramanujanTheta (a^p) (b^p) =
      qPochhammerInfinity (-a^p) ((a*b)^p) * qPochhammerInfinity (-b^p) ((a*b)^p) *
        qPochhammerInfinity ((a*b)^p) ((a*b)^p) := by
    have hq1' : ‖(a^p) * (b^p)‖ < 1 := by
      rw [← mul_pow]
      exact hq1
    rw [theta_eq_thetaProduct_general (a^p) (b^p) hq1', ramanujanThetaProduct]
    rw [← mul_pow]
  have hZp : qPochhammerInfinity ((a*b)^p) ((a*b)^p) ≠ 0 :=
    eulerPochhammerInfinity_ne_zero ((a*b)^p) hq1
  have hE : eulerF (a*b) = Z := rfl
  have hEp : eulerF (a^p*b^p) = qPochhammerInfinity ((a*b)^p) ((a*b)^p) := by
    rw [show a^p*b^p = (a*b)^p by rw [← mul_pow]]
    rfl
  rw [hprod, hXprod, hYprod, hθp, hE, hEp]
  field_simp [hZp]

