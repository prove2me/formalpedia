-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.t22_entry_from_descent_identities
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T09:20:12.524931+00:00
-- url     : https://prove2.me/submissions/5693139f-25d5-4294-b2a6-dfd34929124d

import Definitions.hex_fe.hex_32.Def_Formalism_HermitianCurvature_StatementQ
import Definitions.hex_12.hex_62.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TransferRtt
import Definitions.hex_db.hex_db.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_GBasic
import Definitions.hex_93.hex_11.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_UnitaryWeylNormalHolds
import Definitions.hex_87.hex_64.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_CartanInvolutionConjTransposeMul
import Definitions.hex_e2.hex_b9.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ComplexifiedDerivativeCommutator
import Definitions.hex_6e.hex_32.Def_Formalism_FormalDegreeBessel_FinalWR
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_60.hex_b2.Def_Formalism_YangianSpanCharacter_YangianRelationFirst
import Definitions.hex_01.hex_60.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FirstEmbeddingOne
import Definitions.hex_23.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RegularisedPairingViaPhase
import Definitions.hex_88.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralAeConvergenceContinuity
import Definitions.hex_ff.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TwoByOneBlock
import Definitions.hex_48.hex_26.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GammaFamilyCommuteGenerators
import Definitions.hex_49.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InterlaceSignTwo
import Definitions.hex_67.hex_26.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_MulIntegralStatement
import Definitions.hex_cd.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RestrictionIrrelevantDoubleLevelOperator
import Theorems.hex_e7.hex_c4.Thm_Formalism_FourierDecayAlt_P_Qx8_Rep_zero
import Theorems.hex_55.hex_70.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_add
import Theorems.hex_ab.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_zero
import Theorems.hex_36.hex_c4.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_add
import Theorems.hex_e9.hex_3d.Thm_Formalism_FourierDecayAlt_P_Qx8_first_projection_preserves_ok
import Theorems.hex_89.hex_36.Thm_Formalism_FourierDecayAlt_P_Qx8_xC_sep
import Theorems.hex_05.hex_e1.Thm_Formalism_FourierDecayAlt_P_Qx8_xC_lift
import Theorems.hex_87.hex_5d.Thm_Formalism_FourierDecayAlt_P_Qx8_spectral_at
import Theorems.hex_96.hex_3d.Thm_Formalism_FourierDecayAlt_P_Qx8_proj_exists
import Theorems.hex_7d.hex_8d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_add
import Theorems.hex_e6.hex_c3.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_id
import Theorems.hex_5b.hex_a6.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_add
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset MeasureTheory
open scoped ContDiff InnerProductSpace
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P.Qx8
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace Formalism.FourierDecayAlt.P
theorem _root_.solution : Formalism.FourierDecayAlt.Q.RadialDecompositionOfParts := by
  intro _ _ hC hRT hBr hP Wp Wq _ _ _ _ _ _ P z z' π π' D hPl hD hGG J hJ
  classical
  obtain ⟨hOK, hz, hz', -, -, -, -⟩ := id hPl
  have hsp := fun (g : Mx P.k P.r) (hg : g ∈ Glev P.k P.r (Fin.last P.r) ∩ D) =>
    spectral_at hC hRT hBr P z z' π π' D hPl hD hGG hg
  choose S hS1 hS2 hS3 using hsp
  have hpr := fun σ₀ => proj_exists hP P hOK z z' hz hz' π π' D hD hGG S hS2 hJ σ₀
  choose K hK hKv using hpr
  have hl := fun ρ => xC_lift hOK ρ
  choose ι hι using hl
  have hιeq : ∀ (ρ : M.Ty P) (σ' : M.Ty (P1 P)), (∀ Y, M.xC P ρ Y = M.xC (P1 P) σ' Y) → σ' = ι ρ := by
    intro ρ σ' h
    by_contra hne
    obtain ⟨Y, hY⟩ := xC_sep (first_projection_preserves_ok hOK) hne
    exact hY (by rw [hι, h])
  have hιinj : ∀ ρ ρ', ι ρ = ι ρ' → ρ = ρ' := by
    intro ρ ρ' h
    by_contra hne
    obtain ⟨Y, hY⟩ := xC_sep hOK hne
    exact hY (by rw [← hι, ← hι, h])
  refine ⟨fun ρ => K (ι ρ), fun ρ => hK _, ?_, ?_⟩
  · intro g hg
    ext v
    have hv : v ∈ ⨆ σ, S g hg σ := by rw [hS1]; trivial
    induction hv using Submodule.iSup_induction' with
    | mem σ' v hv =>
      rw [ContinuousLinearMap.sum_apply]
      simp only [hKv _ g hg σ' v hv]
      by_cases hex : ∃ ρ : M.Ty P, ∀ Y, M.xC P ρ Y = M.xC (P1 P) σ' Y
      · obtain ⟨ρ₀, hρ₀⟩ := hex
        have e := hιeq ρ₀ σ' hρ₀
        rw [Finset.sum_eq_single ρ₀, if_pos e, one_smul]
        · intro ρ _ hne
          rw [if_neg, zero_smul]
          intro h
          exact hne (hιinj _ _ (h.symm.trans e))
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [hS3 g hg J hJ σ' hex v hv]
        simp
    | zero => simp
    | add a b _ _ ha hb => rw [map_add, map_add, ha, hb]
  · intro ρ Y g hg
    ext v
    have hv : v ∈ ⨆ σ, S g hg σ := by rw [hS1]; trivial
    induction hv using Submodule.iSup_induction' with
    | mem σ' v hv =>
      rw [hS2 g hg _ (hK _) σ' v hv Y]
      show _ = ((GGl P.k P.r z z' g : ℂ) * M.xC P ρ Y) • K (ι ρ) g v
      by_cases h : σ' = ι ρ
      · rw [h, hι]
      · rw [hKv _ g hg σ' v hv, if_neg h, zero_smul, smul_zero, smul_zero]
    | zero => simp
    | add a b _ _ ha hb => rw [map_add, map_add, ha, hb]
end Formalism.FourierDecayAlt.P
