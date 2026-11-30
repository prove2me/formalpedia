-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SurjectionOntoH4.isBaseChange_psi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T21:05:14.220064+00:00
-- url     : https://prove2.me/submissions/b729fa76-1b7a-426f-b35e-b8d917ae5834

import Mathlib
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_56.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlgebraMapConeRing
import Definitions.hex_02.hex_63.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsAlgHomOfIsBaseChange
import Definitions.hex_ac.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartFormsBaseChange
import Theorems.hex_ff.hex_43.Thm_GlobalTheory_CompanionTheory_SurjectionOntoH4_RelBC_isBaseChange_relOm
import Theorems.hex_87.hex_a9.Thm_GlobalTheory_CompanionTheory_SurjectionOntoH4_etale_Aa
import Theorems.hex_bb.hex_5a.Thm_GlobalTheory_TopForm_formMap_dForm
import Theorems.hex_04.hex_f6.Thm_GlobalTheory_altRestrictScalars_apply
import Theorems.hex_1f.hex_47.Thm_GlobalTheory_jacAlt_apply
import Theorems.hex_9a.hex_c6.Thm_P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
import Theorems.hex_47.hex_57.Thm_P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.TopForm.formMap_dForm
attribute [local simp] GlobalTheory.altRestrictScalars_apply
attribute [local simp] GlobalTheory.jacAlt_apply
attribute [local simp] P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
attribute [local simp] P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SurjectionOntoH4
open CrystallineSemistableComparison.Onto
namespace GlobalTheory.CompanionTheory.SurjectionOntoH4
theorem _root_.solution {K : Type} [Field K] {n d : ℕ} {A : Type} [CommRing A] [Algebra K A] (C : ChartRings K A n d)
    {S : Finset (Fin d)} (θ : R0 K n d S →ₐ[K] C.R S) (hθ : ∀ b, θ (poly n K S b) = toR C S (phi C b))
    (hb : IsBaseChange (Aa C) (thetaLin C θ hθ)) (a : ℕ) : IsBaseChange (Aa C) (psi C θ hθ a) := by
  haveI := etale_Aa C
  letI i1 : Algebra (Aa C) (C.R S) := inferInstanceAs (Algebra (Aa C) (Rb C S))
  letI i2 : Algebra (Bp K n d) (C.R S) := inferInstanceAs (Algebra (Bp K n d) (Rb C S))
  haveI i3 : IsScalarTower (Bp K n d) (Aa C) (C.R S) := inferInstanceAs (IsScalarTower (Bp K n d) (Aa C) (Rb C S))
  have hJ : C.I S ≤ Ideal.span (θ '' (I0 n K S : Set (R0 K n d S))) := by
    refine Ideal.span_le.2 ?_
    rintro _ ⟨k, hk, rfl⟩
    refine Ideal.subset_span ⟨mon K (oneE (Sum.inr k)) (oneE_mem S _), Ideal.subset_span ⟨k, hk, rfl⟩, ?_⟩
    rw [← poly_X, hθ]
    simp [toR, phi]
  exact RelBC.isBaseChange_relOm (K := K) (P := Bp K n d) (Q := Aa C) (R₀ := R0 K n d S) (R := C.R S) θ hθ
    (thetaLin C θ hθ) (fun _ => rfl) hb (I0 n K S) (C.I S) hJ a
    (V := relA C S a) (AddSubgroupClass.subtype (relOm K (C.I S) a)) Subtype.val_injective (fun _ _ => rfl)
    (fun v => v.2) (psi C θ hθ a) (fun _ => rfl)
end GlobalTheory.CompanionTheory.SurjectionOntoH4
