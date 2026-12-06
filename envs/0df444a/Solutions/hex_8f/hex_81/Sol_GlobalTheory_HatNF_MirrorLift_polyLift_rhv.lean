-- Prove2me | solution 1 for GlobalTheory.HatNF.MirrorLift.polyLift_rhv
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T03:25:11.251839+00:00
-- url     : https://prove2.me/submissions/7a80cd91-0f87-46ca-9948-7ea4c18eaf23

import Mathlib
import Definitions.hex_d2.hex_d8.Def_Development_AbelianVarietyTheory_Definitions_Jets_BasicLiftAll
import Definitions.hex_9c.hex_99.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_JdPolyOKPolynomialOperators
import Definitions.hex_b1.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_QuantumMinorSumPolynomialOperatorStatement
import Definitions.hex_90.hex_25.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CapelliDetConjugateTopCoefficientStatement
import Definitions.hex_8b.hex_85.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_AntisymProdEqSumQuantumMinorStatement
import Definitions.hex_53.hex_84.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_LeibnizDetFrameMatrixMatrixUnitStatement
import Definitions.hex_93.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_RightOperatorDualMemOfInfiniteStatement
import Definitions.hex_af.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsDualMatrixFrameFvecStatement
import Definitions.hex_1e.hex_28.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BasicLift
import Definitions.hex_8f.hex_9e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAlgebraFacts
import Definitions.hex_b3.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LiftCapelliOperators
import Definitions.hex_bf.hex_1f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LiftOfFunctions
import Definitions.hex_76.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TopFirstOfParts
import Definitions.hex_61.hex_55.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_PolynomialLiftDualOperatorCombination
import Theorems.hex_ba.hex_45.Thm_Formalism_FourierDecayAlt_P_PartialDerivativeAlgebra_pd_const
import Theorems.hex_83.hex_33.Thm_Formalism_FourierDecayAlt_P_PartialDerivativeAlgebra_pd_mul
import Theorems.hex_60.hex_f9.Thm_Formalism_FourierDecayAlt_P_TLB_radIs_add
import Theorems.hex_8d.hex_1a.Thm_Formalism_FourierDecayAlt_P_TLB_radIs_smul
import Theorems.hex_a0.hex_0f.Thm_Formalism_FourierDecayAlt_P_TLB_radIs_zero
import Theorems.hex_c1.hex_5b.Thm_GlobalTheory_HatNF_MirrorLift_lift_regular
import Theorems.hex_b8.hex_92.Thm_GlobalTheory_HatNF_polyOp_ok
import Theorems.hex_17.hex_71.Thm_GlobalTheory_T_rightOperatorDual_mem_of_infinite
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
open GlobalTheory GlobalTheory.HatNF GlobalTheory.HatNF.MirrorLift
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.REAL Formalism.QuantumDeterminants MeasureTheory GlobalTheory.HatNF
open Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Qx6
open scoped ContDiff
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
theorem solution : ∀ (Wp Wq : Type) [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] (P : M.Par) (Bs : B.RealPlaceData P.k P.r Wp Wq) (X : Q.ActualOps P.k P.r Bs.z Bs.z' Bs.π Bs.π') (μ : Measure (Mt P.k P.r)) (L : LevelData (RA P Bs) P.r) (st : Start (RA P Bs)) (l0 : ℕ) (d : Q.NFData P (RA P Bs)), P5.IsData P Bs.z Bs.z' Bs.π Bs.π' X μ L st l0 → IsNF X d → ∀ y : ℝ, PolyLift P Bs (2 * P.r + P.k + 1) (8 * (P.r + 1) * (2 * P.r + P.k + 1)) (rhv d y) := by
  intro Wp Wq _ _ _ _ _ _ P Bs X μ L st l0 d hD hd y
  let K : Submodule ℂ (RA P Bs) :=
    { carrier := {a | PolyLift P Bs (2 * P.r + P.k + 1) (8 * (P.r + 1) * (2 * P.r + P.k + 1)) a}
      zero_mem' := ⟨[], fun T hT => by simp at hT, TLB.radIs_zero P Bs⟩
      add_mem' := by
        rintro a b ⟨Θ₁, h₁, r₁⟩ ⟨Θ₂, h₂, r₂⟩
        refine ⟨Θ₁ ++ Θ₂, fun T hT => ?_, TLB.radIs_add P Bs ((polyOp_ok _ _ _ _ _ _ _ h₁).1 _)
          ((polyOp_ok _ _ _ _ _ _ _ h₂).1 _) r₁ r₂⟩
        rcases List.mem_append.1 hT with h | h
        · exact h₁ T h
        · exact h₂ T h
      smul_mem' := by
        rintro c a ⟨Θ, h, r⟩
        refine ⟨Θ.map (TLB.smulT c), fun T hT => ?_, TLB.radIs_smul P Bs c r⟩
        obtain ⟨T₀, h₀, rfl⟩ := List.mem_map.1 hT
        obtain ⟨hl, φ, hφ, hc, hc'⟩ := h T₀ h₀
        refine ⟨hl, fun g => c * φ g, by simpa using PartialDerivativeAlgebra.pd_mul (PartialDerivativeAlgebra.pd_const c 0) hφ, fun g => ?_, fun g => ?_⟩
        · show c • T₀.coef g = _
          rw [hc, smul_smul]
        · show (starRingEnd ℂ) c • T₀.coefAdj g = _
          rw [hc', smul_smul, star_mul']
          rfl }
  obtain ⟨b, hb⟩ : ∃ b : ℝ, ∀ (ρ : M.Ty P) (i : Finset.Icc 1 (P.k - 1)), -(M.rho P ρ i : ℝ) ≤ b := by
    obtain ⟨b, hb⟩ := (Set.finite_range fun x : M.Ty P × Finset.Icc 1 (P.k - 1) => -(M.rho P x.1 x.2 : ℝ)).bddAbove
    exact ⟨b, fun ρ i => hb ⟨(ρ, i), rfl⟩⟩
  have hinv : ∀ t : ℝ, b < t → (t : ℂ) ∈ st.inv := by
    intro t ht
    rw [hD.2.2.2.2.2.1]
    intro ρ
    unfold M.xC
    refine Finset.prod_ne_zero_iff.2 fun i hi h0 => ?_
    have h1 := hb ρ ⟨i, hi⟩
    have h2 : t + M.rho P ρ i = 0 := by exact_mod_cast h0
    simp only at h1
    linarith
  refine GlobalTheory.T.rightOperatorDual_mem_of_infinite P _ d K ((fun t : ℝ => (t : ℂ)) '' Set.Ioi (b + 1))
    ((Set.Ioi_infinite _).image Complex.ofReal_injective.injOn) ?_ y
  rintro _ ⟨t, ht, rfl⟩
  have ht' : b + 1 < t := ht
  refine lift_regular hD hd t (hinv t (by linarith)) ?_
  have := hinv (t - 1) (by linarith)
  rwa [Complex.ofReal_sub, Complex.ofReal_one] at this
