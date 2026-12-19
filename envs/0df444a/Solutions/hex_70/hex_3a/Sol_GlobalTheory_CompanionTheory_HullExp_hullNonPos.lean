-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.HullExp.hullNonPos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-19T01:09:47.074654+00:00
-- url     : https://prove2.me/submissions/df37dd44-4c2a-40e0-8f51-a33a8025471e

import Mathlib
import Definitions.hex_83.hex_63.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_EigenvalueSeparation_StableEigenspaces_InterpolationL2Bound
import Definitions.hex_db.hex_81.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PExpFin
import Definitions.hex_28.hex_f6.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_ContinuousAT
import Definitions.hex_4c.hex_3f.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_NormalisedExistence_ExistsNormed
import Definitions.hex_cf.hex_86.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_DiagonalInfinityValues_InfGLValDiag
import Definitions.hex_90.hex_62.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_CommonEigenvectors_KillPoly
import Definitions.hex_e1.hex_94.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsStableBdSub
import Theorems.hex_33.hex_98.Thm_GlobalTheory_CompanionTheory_HullExp_isStable_bdSub
import Theorems.hex_9d.hex_7f.Thm_GlobalTheory_CompanionTheory_HullExp_re_le_of_mem
import Theorems.hex_f0.hex_6c.Thm_GlobalTheory_CompanionTheory_HullExp_mem_bdSub
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_1d.hex_a0.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_In_key
import Theorems.hex_f2.hex_ab.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_9b.hex_c8.Thm_Formalism_L2_Col_CoefPk_finrank_pos
import Theorems.hex_b4.hex_9d.Thm_GlobalTheory_HeckeParts_CentralRel_key
import Theorems.hex_47.hex_a9.Thm_GlobalTheory_RowPar_LocWIndep_at
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_80.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimC_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Polynomial Formalism.L2.Host
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DiscSpec GlobalTheory.CompanionTheory.CTFin GlobalTheory.CompanionTheory.CTSmooth
open PositivityTheory.Rg.Rs PositivityTheory.Rg.Rs.PExpFin
open GlobalTheory.CompanionTheory.HullExp
namespace GlobalTheory.CompanionTheory.HullExp
theorem _root_.solution : PositivityTheory.Rg.BcB.E.E3.HullNonPos := by
  intro E _ _ _ N S hS φ hφ r hr hrN c hc
  have hd : (0 : ℝ) < Module.finrank ℚ E := by exact_mod_cast Module.finrank_pos
  have key : ∀ ψ ∈ S, ψ ∈ bdSub (E := E) (N := N) r (An.rho E N r) := fun ψ hψ =>
    mem_bdSub hr hrN (hS ψ hψ).1 fun c' hc' => by
      have := (hS ψ hψ).2 r hr hrN c' hc'
      rw [pE, sub_nonpos, div_le_iff₀ hd] at this
      rw [An.rho]
      linarith
  have hmem : φ ∈ bdSub (E := E) (N := N) r (An.rho E N r) :=
    (Submodule.mem_sInf.1 hφ) _ ⟨key, isStable_bdSub r _⟩
  have := re_le_of_mem hmem hc
  rw [pE, sub_nonpos, div_le_iff₀ hd]
  rw [An.rho] at this
  linarith
end GlobalTheory.CompanionTheory.HullExp
