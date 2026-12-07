-- Prove2me | solution 1 for GlobalTheory.NRows.Parts.h42
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T22:28:15.933741+00:00
-- url     : https://prove2.me/submissions/a28d3c94-dde5-46dc-9151-673c78c35206

import Mathlib
import Definitions.hex_aa.hex_46.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_GoodIdempotentFixesOfOnlySeriesOfLabelActs
import Definitions.hex_9f.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsSemisimpleGaloisRepWeightsStatement
import Definitions.hex_4c.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HeckeGaloisOfUnramifiedMatchStatement
import Definitions.hex_2d.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HeckeGaloisRepQbarConjugateUniqueStatement
import Definitions.hex_05.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsHeckeGaloisQOfIsHeckeGaloisStatement
import Definitions.hex_47.hex_20.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnramifiedMatchOfHeckeGaloisStatement
import Definitions.hex_28.hex_04.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HeckeGaloisLocalWeightsStatement
import Definitions.hex_69.hex_19.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HeckeGaloisLocalWeightsDeRhamStatement
import Definitions.hex_02.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TwistedMuPartInBaseChangeStatement
import Definitions.hex_0a.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RowParamOfThetaLiftBaseChangeStatement
import Definitions.hex_d5.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PartsGiveDimension
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_52.hex_70.Thm_GlobalTheory_T_row_param_of_thetaLift_baseChange
import Theorems.hex_41.hex_67.Thm_GlobalTheory_T_twisted_mu_part_in_base_change
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_06.hex_18.Thm_ReciprocityTheory_PGsh_a1
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain Polynomial
open GlobalTheory GlobalTheory.NRows GlobalTheory.NRows.Parts
namespace GlobalTheory.NRows.Parts
theorem _root_.solution (D : D7) (a : SumRepresentations.AdmAt D) (s : GlobalTheory.RowCopy.RowSize D) (hk : GlobalTheory.RowCopy.HeckeSplitOne D)
    (l : ∀ i : D.nd.Loc, GlobalTheory.RowCopy.LamPos D (D.nd.mu i) (D.nd.j i)) (th : GlobalTheory.RowCopy.ThetaOne D) : SumRepresentations.ReducedParameterProposition D := by
  obtain ⟨⟨t0, hO, a1, a2, a3, a4, a5⟩, a7⟩ := a
  intro i σ hσ
  obtain ⟨P, hP⟩ := th i σ hσ
  obtain ⟨Pa, hPa⟩ := a1 i P
  obtain ⟨Sig, h1, h2⟩ := GlobalTheory.T.row_param_of_thetaLift_baseChange D t0 a3 a4 a5 i σ P Pa hP hPa (GlobalTheory.T.twisted_mu_part_in_base_change D t0 a3 a5 a7 s hk i σ P Pa hσ hP hPa)
  refine ⟨⟨⟨_, (l i σ).2 hσ, (l i σ).1⟩, P, hP⟩, Sig, h1, fun P' hP' => ?_⟩
  obtain rfl : P = P' := by
    by_contra hne
    exact hP.1 (le_bot_iff.1 ((le_inf hP.2 hP'.2).trans ((D.naut.typeV_indep i).pairwiseDisjoint hne).le_bot))
  exact h2
end GlobalTheory.NRows.Parts
