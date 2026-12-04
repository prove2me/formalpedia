-- Prove2me | solution 1 for GlobalTheory.HTPlaceLeaf.modK_yP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T06:28:02.32098+00:00
-- url     : https://prove2.me/submissions/875612f6-a5e4-49a0-88b0-3ab08b9a6e1b

import Mathlib
import Definitions.hex_a6.hex_1a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_NGHTie
import Definitions.hex_eb.hex_c7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocalSplitTypeMixedSecond
import Definitions.hex_32.hex_f7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_StepNormOneOfLeaves
import Definitions.hex_ad.hex_ef.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocFacts
import Definitions.hex_9e.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalHeightScaling
import Definitions.hex_3c.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalModelModulusPropertiesOnUnits
import Definitions.hex_03.hex_63.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalHeightBasePairEqModuleProduct
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_89.hex_70.Thm_Formalism_MainNotions_BridgeLemma_oth_ne_zero
import Theorems.hex_7f.hex_19.Thm_Formalism_MainNotions_BridgeLemma_unitAt_eq
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_e9.hex_48.Thm_GlobalTheory_ModuleUnits_modK_units
import Theorems.hex_dd.hex_88.Thm_P2M_Formalism_L2_SG_Pf_LocFacts_unitPart_mem__529dbb2f6d28


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermLoc
  Formalism.L2.SG.RowsConc Formalism.HermitianLatticeCounting.ExpansionTerms ValuativeRel
open GlobalTheory GlobalTheory.HTPlaceLeaf
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.HTPlaceLeaf
theorem _root_.solution (D : D7) (Z : LocDat D) (p : PlF D) :
    (Z.M p).modK (algebraMap _ _ (Formalism.L2.SG.Pf.AtPt.yP Z p)) = (Z.M p).modK (algebraMap _ _ (Z.δ p)) := by
  obtain ⟨hmul, -, hone⟩ := GlobalTheory.ModuleUnits.modK_units (Z.M p) (Z.agree p).1
  have hO : (Z.M p).L.O = (D.s.atP p).O := (Z.agree p).2.2.2.1
  have e1 : algebraMap (D.s.atP p).Fp (D.s.atP p).Ep (Formalism.L2.SG.Pf.AtPt.yP Z p) =
      algebraMap _ _ (Z.δ p) * (D.s.atP p).ιE ((uP p : ℚ) : D.host.E) := by
    unfold Formalism.L2.SG.Pf.AtPt.yP
    rw [map_mul, ← (D.s.atP p).compat, map_ratCast (algebraMap D.host.F D.host.E)]
  have hu : (D.s.atP p).ιE ((uP p : ℚ) : D.host.E) * (D.s.atP p).ιE ((Formalism.MainNotions.BridgeLemma.oth p : ℕ) : D.host.E) = 1 := by
    rw [← map_mul, Formalism.MainNotions.BridgeLemma.unitAt_eq p]
    have h0 : ((Formalism.MainNotions.BridgeLemma.oth p : ℕ) : D.host.E) ≠ 0 := by
      exact_mod_cast Formalism.MainNotions.BridgeLemma.oth_ne_zero p
    push_cast
    rw [inv_mul_cancel₀ h0, map_one]
  have h1 : (Z.M p).modK ((D.s.atP p).ιE ((uP p : ℚ) : D.host.E)) = 1 := by
    refine hone _ (hO ▸ Formalism.L2.SG.Pf.LocFacts.unitPart_mem₂ p) ⟨_, ?_, hu⟩
    rw [hO, map_natCast]; exact natCast_mem _ _
  have uδ : IsUnit (algebraMap (D.s.atP p).Fp (D.s.atP p).Ep (Z.δ p)) := (Ne.isUnit (Z.agree p).2.1).map _
  have uu : IsUnit ((D.s.atP p).ιE ((uP p : ℚ) : D.host.E)) := IsUnit.of_mul_eq_one _ hu
  rw [e1, hmul _ _ uδ uu, h1, mul_one]
end GlobalTheory.HTPlaceLeaf
