-- Prove2me | solution 1 for P2M_GlobalTheory_ConjScalar_LiftPart_tri_solve__9c719c9cd2a2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T13:47:57.148188+00:00
-- url     : https://prove2.me/submissions/a49ef8b8-e31c-4afa-b7ab-1353ab8fe999

import Mathlib
import Definitions.hex_9d.hex_e9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ConjScalarThm
import Definitions.hex_ee.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReadingsExistRow
import Definitions.hex_f5.hex_5e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweUnram_eefddb7069b11965
import Definitions.hex_91.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaFormEigenMemSinglePartStatement
import Definitions.hex_a7.hex_36.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ConjugateThetaLiftMatchedHeckeCombinationStatement
import Definitions.hex_61.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ConjugateSplittingUnramifiedHyperspecialFixStatement
import Definitions.hex_f2.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SphericalThetaCorrespondenceInertPlaceOfHoweStatement
import Definitions.hex_d6.hex_67.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaVacuumHeckeIdentitySplitPlace
import Definitions.hex_51.hex_8f.Def_Formalism_LocalToGlobal_JointCharacters_LocEMulLocE
import Definitions.hex_c7.hex_df.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CardKerSubspacesAndHeckePolyOfConvolution
import Definitions.hex_20.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ConjugateDatumLiftJointEigenspaceIntoOnePart
import Theorems.hex_3c.hex_44.Thm_GlobalTheory_ConjScalar_LiftPart_tri_solve
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_8a.hex_f8.Thm_GlobalTheory_SphLabelOps_SameDC_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.ConjScalar GlobalTheory.ConjScalar.LiftPart
open GlobalTheory.Hk3
variable {D : D7}
namespace GlobalTheory.ConjScalar.LiftPart
theorem _root_.solution {X : Type} [AddCommGroup X] [Module ℂ X] (n : ℕ) (z : ℕ → ℕ → ℂ) (α : ℕ → ℂ) (hz : ∀ k, z k k ≠ 0) :
    ∃ β : ℕ → ℂ, ∀ (F : X) (T : ℕ → X),
      (∀ k, k ≤ n → α k • F = ∑ j ∈ Finset.range (n + 1), (if j ≤ k then z k j else 0) • T j) →
      ∀ k, k ≤ n → T k = β k • F := by
  obtain ⟨β, hβ⟩ := tri_solve (X := X) z α hz (n + 1)
  refine ⟨β, fun F T h k hk => hβ F T (fun k' hk' => ?_) k (by omega)⟩
  rw [h k' (by omega)]
  refine (Finset.sum_congr rfl fun j hj => ?_).trans
    (Finset.sum_subset (Finset.range_subset_range.2 (by omega)) fun j hj hj' => ?_)
  · rw [Finset.mem_range] at hj
    rw [if_pos (by omega)]
  · rw [Finset.mem_range] at hj hj'
    rw [if_neg (by omega), zero_smul]
end GlobalTheory.ConjScalar.LiftPart
