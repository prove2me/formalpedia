-- Prove2me | solution 1 for Formalism.L2.SG.Pf.LMK.isTopSys_topS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T08:00:08.339481+00:00
-- url     : https://prove2.me/submissions/d909f159-299f-42c7-8cd2-5ce9bcb2a265

import Mathlib
import Definitions.hex_b1.hex_2e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DataCut
import Definitions.hex_0b.hex_54.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SupportDatum_DeterminantFormIdentity
import Definitions.hex_d0.hex_4a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalOrbitGerms
import Definitions.hex_69.hex_43.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocModel
import Definitions.hex_5e.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralReduction
import Definitions.hex_9d.hex_7c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_KernelNonzeroModulusDeterminantEq
import Definitions.hex_06.hex_e5.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_ProdFormulaE
import Definitions.hex_d2.hex_19.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_GlobalConditionOfProductFormula
import Definitions.hex_41.hex_c4.Def_Development_AutomorphicArithmetic_BlochKatoExtensions_FundamentalExactSequenceContinuityAllTheories
import Definitions.hex_10.hex_d5.Def_Formalism_LocalRingCardinality_SpanPowerMembership_LocAtB
import Definitions.hex_cc.hex_9f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocModelKS
import Theorems.hex_57.hex_98.Thm_Formalism_L2_SG_Pf_LMK_uU_val
import Theorems.hex_78.hex_87.Thm_Formalism_L2_SG_Pf_LMK_etaH_sum
import Theorems.hex_4a.hex_cb.Thm_Formalism_L2_SG_Pf_LMK_exists_shift
import Theorems.hex_63.hex_d2.Thm_Formalism_L2_SG_Pf_LMK_top_same
import Theorems.hex_28.hex_57.Thm_UpperTheory_Mu_exists_shift


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups Formalism.FourierDecayAlt Formalism.L2.SG.DataInst
open Classical ValuativeRel
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.LMK
variable {D : Formalism.BasicNotions.D7}
namespace Formalism.L2.SG.Pf.LMK
theorem _root_.solution {δ : ∀ p : PlF D, (D.s.atP p).Fp} {M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep}
    (hA : ∀ p, Agree δ M p) (T T' : ℕ) (p : PlF D) (Y : Finset (TB.Pt D.host.E)) (un : Bool)
    (hun : un = true → (∀ h ∈ Y, A5.InGLR (M p).R (etaH δ T T' (D.R.rS + 1 - 1) p h)) ∧ tau0 p T T' ∈ (M p).R) :
    PB.IsTopSys (topS M δ T T' p) Y un := by
  have hm : D.R.rS + 1 - 1 ≤ D.R.rS := by omega
  refine ⟨LocModel.placeOf M (fun q => (hA q).1) p, uU δ p (D.R.rS + 1) 1, tau0 p T T',
    etaH δ T T' (D.R.rS + 1 - 1) p, D.R.rS + 1 - 1, fun h _ => etaH_sum T T' p (hA p).2.1 hm h, hun,
    fun Θ hper hag => ⟨fun t t' ht _ h _ h' _ => top_same (M p).R (M p).psiR (D.s.atP p).ιE (uU δ p (D.R.rS + 1) 1)
      (tau0 p T T') (etaH δ T T' (D.R.rS + 1 - 1) p) _ (fun h => etaH_sum T T' p (hA p).2.1 hm h) Θ hper hag
      (fun t ht => by rw [uU_val (hA p).2.1]; exact exists_shift p (hA p).2.1 T T' _ _ ht) t t' ht h h',
      fun _ _ _ _ => rfl, rfl, rfl⟩⟩
end Formalism.L2.SG.Pf.LMK
