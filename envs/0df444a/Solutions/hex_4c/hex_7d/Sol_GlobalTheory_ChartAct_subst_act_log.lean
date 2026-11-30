-- Prove2me | solution 1 for GlobalTheory.ChartAct.subst_act_log
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:17:11.685676+00:00
-- url     : https://prove2.me/submissions/f2d3b511-c141-4c38-bb85-e55b29af71f4

import Mathlib
import Definitions.hex_1c.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ResidueEqZeroIffV
import Definitions.hex_63.hex_60.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_FlatGenInjective
import Definitions.hex_63.hex_1f.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_BilLActRight
import Definitions.hex_2a.hex_37.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_EigDirInt
import Definitions.hex_c0.hex_2d.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_FrTanDir
import Definitions.hex_07.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegersActIntegralChartEigenDirections
import Theorems.hex_78.hex_36.Thm_GlobalTheory_ChartAct_logOf_eq
import Theorems.hex_53.hex_4d.Thm_GlobalTheory_LawLog_cc_oneVar
import Theorems.hex_52.hex_b0.Thm_GlobalTheory_LawLog_hs_oneVar
import Theorems.hex_47.hex_fb.Thm_GlobalTheory_LawLog_subst_oneVar
import Theorems.hex_f9.hex_fd.Thm_GlobalTheory_TwistCheck_log_act


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ChartAct
open NumberField MvPowerSeries IsLocalRing ReciprocityTheory.PGsh ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.FGDepth GlobalTheory.CharDepth
  GlobalTheory.FactorDepth GlobalTheory.IndefiniteRowSideFullHecke.TypedPartSplitPrimes GlobalTheory.PrimePart GlobalTheory.LawLog
namespace GlobalTheory.ChartAct
theorem _root_.solution {k O : Type} [CommRing k] [Algebra ℚ k] [CommRing O] {d : ℕ} (G : Germ.FGLaw k d)
    (A : Germ.OAct O G) (a : O) (b : Fin d) :
    subst (fun i => subst (oneVar k d) (A.act a i)) (subst (oneVar k d) (GlobalTheory.FormalLog.logOf G b)) =
      ∑ j, coeff (Finsupp.single ((0 : Fin 1), j) 1) (A.act a b) •
        (subst (oneVar k d) (GlobalTheory.FormalLog.logOf G j) : MvPowerSeries (Fin d) k) := by
  rw [subst_oneVar _ cc_oneVar _ (A.const a), logOf_eq, GlobalTheory.TwistCheck.log_act, ← coe_substAlgHom hs_oneVar, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← smul_eq_C_mul, map_smul]
  rfl
end GlobalTheory.ChartAct
