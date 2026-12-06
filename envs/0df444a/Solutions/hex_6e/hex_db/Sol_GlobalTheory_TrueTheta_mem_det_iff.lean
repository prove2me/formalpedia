-- Prove2me | solution 1 for GlobalTheory.TrueTheta.mem_det_iff
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T05:04:29.461754+00:00
-- url     : https://prove2.me/submissions/edc38abf-984c-44a3-85ad-233c0b69c228

import Mathlib
import Definitions.hex_ec.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_WeilJacquetShalikaLaw
import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Definitions.hex_5b.hex_d4.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_FrameTransport
import Definitions.hex_6e.hex_d2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PsiEDef
import Definitions.hex_b6.hex_ab.Def_Formalism_LocalRingCardinality_DataKerP
import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_d3.hex_01.Def_Formalism_SharpRestriction_Divisibility_ZetaProductPairs
import Definitions.hex_15.hex_cd.Def_Formalism_SharpRestriction_Divisibility_InnerProductFormulaField
import Definitions.hex_6c.hex_a0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobAut
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_d7.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_WeilOperatorVacuumExactConstantEvenRank
import Definitions.hex_be.hex_62.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CharacterTrivialAtInertPrimes
import Definitions.hex_f1.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUnitaryExtension
import Definitions.hex_b9.hex_37.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsWeilOfVacuum
import Definitions.hex_9e.hex_11.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OddEqOfEven
import Definitions.hex_bd.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormSqMulGaussianLatticeTranslateEqShifted
import Definitions.hex_a7.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsTwoTorsionCMPointAllConjugates
import Definitions.hex_d4.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaVacuaConjugatesCmPoints
import Definitions.hex_d3.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaTaylorCoeffsAlgebraicAtComplexMultiplicatio
import Definitions.hex_0e.hex_78.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CmThetaTaylorCoeffAlgebraicAndConjugate
import Definitions.hex_ac.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntegralJAndAlgebraicData
import Definitions.hex_23.hex_50.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TaylorCoeffConjugateSeries
import Definitions.hex_ff.hex_59.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_WeilRepresentationCommHeisenbergIntertwiner
import Definitions.hex_0e.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaFunctionsAllLevelsClosure
import Definitions.hex_2a.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLocalComponentUnitaryMatrix
import Definitions.hex_6c.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IdealPeriodLatticeOfCurveDatum
import Definitions.hex_31.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsTriv
import Definitions.hex_96.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsMovesOfSelfDual
import Theorems.hex_06.hex_4f.Thm_GlobalTheory_TrueTheta_det_mem
import Theorems.hex_3f.hex_d0.Thm_GlobalTheory_TrueTheta_det_one_add
import Theorems.hex_f6.hex_32.Thm_GlobalTheory_TrueTheta_maps_iff
import Theorems.hex_b2.hex_d1.Thm_GlobalTheory_TrueTheta_mul_int
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
noncomputable section
open GlobalTheory GlobalTheory.TrueTheta
variable {E A : Type} [Field E] [NumberField E] [CommRing A] {S : Subring A} {ι : E →+* A} {N : ℕ}
  {g₁ g₂ : GL (Fin N) A} {L₁ L₂ : Submodule (𝓞 E) (Fin N → E)}
theorem solution (hden : ∀ {κ : Type} [Fintype κ] (y : κ → A), ∃ m : ℕ, 0 < m ∧ ∀ i, (m : A) * y i ∈ S)
    (happ : ∀ (y : A) {m : ℕ}, 0 < m → ∃ b : E, ∃ s ∈ S, ι b = y + (m : A) * s)
    (hint : ∀ e, ι e ∈ S ↔ IsIntegral ℤ e)
    (m₁ : ∀ x, x ∈ L₁ ↔ ∀ i, (((g₁⁻¹ : GL (Fin N) A) : Matrix (Fin N) (Fin N) A).mulVec fun j => ι (x j)) i ∈ S)
    (m₂ : ∀ x, x ∈ L₂ ↔ ∀ i, (((g₂⁻¹ : GL (Fin N) A) : Matrix (Fin N) (Fin N) A).mulVec fun j => ι (x j)) i ∈ S)
    (a : E) : a ∈ Submodule.span (𝓞 E)
      {x | ∃ B : Matrix (Fin N) (Fin N) E, (∀ v ∈ L₁, B.mulVec v ∈ L₂) ∧ x = B.det} ↔
      (((Matrix.GeneralLinearGroup.det (g₁⁻¹ * g₂))⁻¹ : Aˣ) : A) * ι a ∈ S := by
  set J := Submodule.span (𝓞 E) {x | ∃ B : Matrix (Fin N) (Fin N) E, (∀ v ∈ L₁, B.mulVec v ∈ L₂) ∧ x = B.det} with hJ
  set u : Aˣ := Matrix.GeneralLinearGroup.det (g₁⁻¹ * g₂) with hu
  have hdet : ∀ B : Matrix (Fin N) (Fin N) E, ((u⁻¹ : Aˣ) : A) * ι B.det =
      (((g₂⁻¹ : GL (Fin N) A) : Matrix (Fin N) (Fin N) A) * B.map ι *
        (g₁ : Matrix (Fin N) (Fin N) A)).det := by
    intro B
    rw [hu, ← map_inv, mul_inv_rev, inv_inv, Matrix.GeneralLinearGroup.val_det_apply, Units.val_mul, Matrix.det_mul,
      Matrix.det_mul, Matrix.det_mul, RingHom.map_det, RingHom.mapMatrix_apply]
    ring
  constructor
  · intro ha
    induction ha using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨B, hA, rfl⟩ := hx
      rw [hdet]
      exact det_mem _ ((maps_iff hden happ m₁ m₂ B).1 hA)
    | zero => simp
    | add x y _ _ hx hy => rw [map_add, mul_add]; exact add_mem hx hy
    | smul c x _ hx =>
      rw [Algebra.smul_def, map_mul, mul_left_comm]
      exact mul_mem ((hint _).2 c.isIntegral_coe) hx
  · intro ha
    set G₁ : Matrix (Fin N) (Fin N) A := (g₁ : Matrix (Fin N) (Fin N) A) with hG₁
    set G₂ : Matrix (Fin N) (Fin N) A := ((g₂⁻¹ : GL (Fin N) A) : Matrix (Fin N) (Fin N) A) with hG₂
    obtain ⟨n₁, hn₁, d₁⟩ := hden (fun p : Fin N × Fin N => G₁ p.1 p.2)
    obtain ⟨n₂, hn₂, d₂⟩ := hden (fun p : Fin N × Fin N => G₂ p.1 p.2)
    obtain ⟨k, hk, dk⟩ := hden (fun _ : Unit => (u : A))
    replace dk := dk ()
    have hsand : ∀ X : Matrix (Fin N) (Fin N) A, (∀ i j, X i j ∈ S) →
        ∀ i j, (G₂ * (((n₁ * n₂ : ℕ) : A) • X) * G₁) i j ∈ S := by
      intro X hX
      have : G₂ * (((n₁ * n₂ : ℕ) : A) • X) * G₁ = ((n₂ : A) • G₂) * X * ((n₁ : A) • G₁) := by
        simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, Nat.cast_mul]
      rw [this]
      exact mul_int _ (mul_int _ (fun i j => d₂ (i, j)) hX) fun i j => d₁ (i, j)
    have hn : 0 < n₁ * n₂ := Nat.mul_pos hn₁ hn₂
    generalize n₁ * n₂ = n at hsand hn
    have hnJ : ((n ^ N : ℕ) : E) ∈ J := by
      refine Submodule.subset_span ⟨(n : E) • 1, (maps_iff hden happ m₁ m₂ _).2 ?_, by simp⟩
      have : ((n : E) • (1 : Matrix (Fin N) (Fin N) E)).map ι = (n : A) • 1 := by
        ext i j
        by_cases h : i = j <;> simp [Matrix.one_apply, h]
      rw [this]
      refine hsand 1 fun i j => ?_
      rw [Matrix.one_apply]
      split_ifs
      · exact one_mem _
      · exact zero_mem _
    have hnN : 0 < n ^ N := pow_pos hn N
    generalize n ^ N = l at hnJ hnN
    have hm : 0 < l * k := Nat.mul_pos hnN hk
    choose b s hs e using fun i j => happ (((g₂ * g₁⁻¹ : GL (Fin N) A) : Matrix (Fin N) (Fin N) A) i j)
      (Nat.mul_pos hm hn)
    have eA : G₂ * (Matrix.of b).map ι * G₁ = 1 + ((l * k : ℕ) : A) • (G₂ * ((n : A) • Matrix.of s) * G₁) := by
      have : (Matrix.of b).map ι = ((g₂ * g₁⁻¹ : GL (Fin N) A) : Matrix (Fin N) (Fin N) A) +
          ((l * k : ℕ) : A) • (n : A) • Matrix.of s := by
        ext i j
        simp only [Matrix.map_apply, Matrix.of_apply, e, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Nat.cast_mul,
          mul_assoc]
      rw [this, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, hG₁, hG₂, ← Units.val_mul, ← Units.val_mul]
      simp
    have hX := hsand (Matrix.of s) hs
    have hAJ : (Matrix.of b).det ∈ J := by
      refine Submodule.subset_span ⟨_, (maps_iff hden happ m₁ m₂ _).2 fun i j => ?_, rfl⟩
      rw [eA, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply]
      refine add_mem ?_ (mul_mem (natCast_mem _ _) (hX i j))
      split_ifs
      · exact one_mem _
      · exact zero_mem _
    obtain ⟨t, ht, et⟩ := det_one_add _ hX (l * k)
    rw [← eA, ← hdet] at et
    obtain ⟨r, w, hw, er⟩ := happ (((u⁻¹ : Aˣ) : A) * ι a) hm
    have hr' : ι r ∈ S := er ▸ add_mem ha (mul_mem (natCast_mem _ _) hw)
    have hr := (hint r).1 hr'
    have hc : IsIntegral ℤ ((l : E)⁻¹ * (a - r * (Matrix.of b).det)) := by
      rw [← hint]
      have := mul_mem dk (sub_mem (neg_mem hw) (mul_mem hr' ht))
      convert this using 1
      have h : ι (l : E)⁻¹ * (l : A) = 1 := by
        rw [← map_natCast ι, ← map_mul, inv_mul_cancel₀ (Nat.cast_ne_zero.2 hnN.ne'), map_one]
      have h' := u.mul_inv
      rw [map_mul, map_sub, map_mul]
      push_cast at et er
      generalize ((u⁻¹ : Aˣ) : A) = u' at *
      linear_combination (-ι (l : E)⁻¹ * u) * er - (ι (l : E)⁻¹ * u * ι r) * et +
        (k * u * (-w - ι r * t)) * h - ι (l : E)⁻¹ * (ι a - ι r * ι (Matrix.of b).det) * h'
    have := add_mem ((J).smul_mem (⟨_, hc⟩ : 𝓞 E) hnJ)
      ((J).smul_mem (⟨_, hr⟩ : 𝓞 E) hAJ)
    convert this using 1
    change a = (l : E)⁻¹ * (a - r * (Matrix.of b).det) * l + r * (Matrix.of b).det
    have : (l : E) ≠ 0 := Nat.cast_ne_zero.2 hnN.ne'
    field_simp
    ring
