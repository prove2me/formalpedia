-- Prove2me | solution 1 for GlobalTheory.UnitFrameGen.frames_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T22:58:28.945004+00:00
-- url     : https://prove2.me/submissions/f979e59d-b674-4e0b-8339-9c7ecef80af1

import Mathlib
import Definitions.hex_25.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_BaseNorm
import Definitions.hex_c6.hex_a4.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_Reframe
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_f4.hex_4c.Def_Formalism_LocalToGlobal_ProjectiveLattices_NrmContPf
import Definitions.hex_81.hex_dd.Def_Formalism_LocalToGlobal_ProjectiveLattices_AxHSup
import Definitions.hex_00.hex_2c.Def_Formalism_LocalToGlobal_ProjectiveLattices_DivFinOfLawA3
import Definitions.hex_92.hex_f2.Def_Formalism_LocalToGlobal_ProjectiveLattices_FnTrdegOf
import Definitions.hex_bf.hex_79.Def_Formalism_LocalToGlobal_ProjectiveLattices_RegQFree
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_74.hex_5c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_MaxBoundPf
import Definitions.hex_b6.hex_57.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ThetaPointsChangeLevelIsometryLinearMap
import Definitions.hex_61.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsSecGeneratorFibre
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_ab.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_UnitFramesGeneratorRatioModulusOne
import Theorems.hex_18.hex_ec.Thm_GlobalTheory_UnitFrameGen_eq_of_norm_periodic
import Theorems.hex_ce.hex_60.Thm_GlobalTheory_AmpleLocal_Sc_mul
import Theorems.hex_b5.hex_44.Thm_GlobalTheory_MulPull_HasGen_inv
import Theorems.hex_5e.hex_23.Thm_GlobalTheory_MulPull_HasGen_mul
import Theorems.hex_65.hex_eb.Thm_GlobalTheory_MulSplit_IsG_mul
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_88.hex_17.Thm_GlobalTheory_PairingLevels_Rep_inv
import Theorems.hex_90.hex_c2.Thm_GlobalTheory_PairingLevels_Rep_mul
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_32.hex_da.Thm_GlobalTheory_UU_IsWt_mul
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_eb.hex_6a.Thm_GlobalTheory_WeilMul_CommV_mul
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
import Theorems.hex_cb.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_mul
import Theorems.hex_83.hex_67.Thm_ReciprocityTheory_L2DbarEstimates_CkR_mul
import Theorems.hex_8a.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mul
import Theorems.hex_23.hex_0f.Thm_ReciprocityTheory_L2DbarEstimates_Holo_mul
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_d7.hex_58.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_mul
import Theorems.hex_cd.hex_c7.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.FrameNorm GlobalTheory.Reg
open AlgebraicGeometry CategoryTheory ReciprocityTheory.ChartRestriction.G.Semi MeasureTheory
open scoped Matrix
noncomputable section
open GlobalTheory GlobalTheory.UnitFrameGen
namespace GlobalTheory.UnitFrameGen
theorem _root_.solution {g : ℕ} {ι : Type} (Λ : AddSubgroup (Fin g → ℂ))
    (hΛ : Submodule.span ℝ (Λ : Set (Fin g → ℂ)) = ⊤) (O : ι → Set (Fin g → ℂ)) (ho : ∀ j, IsOpen (O j))
    (hcov : ∀ z, ∃ j, z ∈ O j) (hper : ∀ j, ∀ a ∈ Λ, ∀ z ∈ O j, z + a ∈ O j)
    (fr fr' : ι → (Fin g → ℂ) → ℂ) (c : ι → ι → (Fin g → ℂ) → ℂ) (m : (Fin g → ℂ) → (Fin g → ℂ) → ℝ)
    (hd : ∀ j, DifferentiableOn ℂ (fr j) (O j)) (hd' : ∀ j, DifferentiableOn ℂ (fr' j) (O j))
    (hn : ∀ j, ∀ z ∈ O j, fr j z ≠ 0)
    (hc : ∀ j j' z, z ∈ O j → z ∈ O j' → fr j z = c j j' z * fr j' z)
    (hc' : ∀ j j' z, z ∈ O j → z ∈ O j' → fr' j z = c j j' z * fr' j' z)
    (h0 : ∀ j, 0 ∈ O j → fr' j 0 = fr j 0)
    (hm : ∀ j, ∀ a ∈ Λ, ∀ z ∈ O j, ‖fr j z‖ = m a z * ‖fr j (z + a)‖)
    (hm' : ∀ j, ∀ a ∈ Λ, ∀ z ∈ O j, ‖fr' j z‖ = m a z * ‖fr' j (z + a)‖) :
    ∀ j, ∀ z ∈ O j, fr' j z = fr j z := by
  choose J hJ using hcov
  obtain ⟨ρ, hρ⟩ : ∃ ρ : (Fin g → ℂ) → ℂ, ∀ j, ∀ z ∈ O j, fr' j z = ρ z * fr j z :=
    ⟨fun z => fr' (J z) z / fr (J z) z, fun j z h => by
      have := hn _ _ (hJ z)
      rw [hc j (J z) z h (hJ z), hc' j (J z) z h (hJ z)]
      field_simp⟩
  have hdρ : Differentiable ℂ ρ := fun z => by
    have d3 := ((hd' (J z)).mul ((hd (J z)).inv (hn _))).congr (f₁ := ρ) (fun z' h => by
      have := hn _ _ h
      show ρ z' = fr' (J z) z' * (fr (J z) z')⁻¹
      rw [hρ _ _ h]; field_simp)
    exact d3.differentiableAt ((ho _).mem_nhds (hJ z))
  have h1 : ρ 0 = 1 := by
    have e := hρ _ _ (hJ 0)
    rw [h0 _ (hJ 0)] at e
    exact (mul_eq_right₀ (hn _ _ (hJ 0))).1 e.symm
  have hp : ∀ a ∈ Λ, ∀ z, ‖ρ (z + a)‖ = ‖ρ z‖ := fun a ha z => by
    have e1 := hm _ a ha z (hJ z)
    have e2 := hm' _ a ha z (hJ z)
    rw [hρ _ _ (hJ z), hρ _ _ (hper _ a ha z (hJ z)), norm_mul, norm_mul] at e2
    apply mul_right_cancel₀ (norm_ne_zero_iff.2 (hn _ _ (hJ z)))
    rw [e2, e1]; ring
  intro j z hz
  rw [hρ j z hz, eq_of_norm_periodic Λ hΛ ρ hdρ hp z 0, h1, one_mul]
end GlobalTheory.UnitFrameGen
