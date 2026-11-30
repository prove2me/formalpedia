-- Prove2me | solution 1 for GlobalTheory.DepthBoundProbe.lR_lastPos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T00:53:35.323609+00:00
-- url     : https://prove2.me/submissions/773a19a9-35cc-480b-bbf7-0b18d2fc4916

import Mathlib
import Definitions.hex_1b.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_H1algStatement
import Definitions.hex_ea.hex_59.Def_Formalism_LocalToGlobal_ProjectiveLattices_DepRun
import Definitions.hex_f8.hex_ab.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_SpanResCharNeBot
import Definitions.hex_14.hex_27.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_WeightFloorInequalities
import Definitions.hex_fc.hex_be.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_OrientationExclusive
import Theorems.hex_85.hex_c0.Thm_GlobalTheory_DepthBoundProbe_dimY_eq
import Theorems.hex_ba.hex_4c.Thm_GlobalTheory_DepthBoundProbe_kappa_last
import Theorems.hex_d1.hex_71.Thm_Formalism_MainNotions_DIV_Cons_ofGaps_last
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.DepthBoundProbe
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions Formalism.MainNotions.DIV.Cons Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
variable {D : D7} {L : SizeData₂ D} {P : ParameterChoice' D L}
namespace GlobalTheory.DepthBoundProbe
theorem _root_.solution (Tp : ParamsT D L P) (hK : DV.KapDef D) {j : ℕ} (hj : InR D j) : (lR Tp hK j).LastPos := by
  intro τ i hi
  have hn : ¬ i.1 + 1 < (D.R.sigW j).1 := by omega
  have hk := kappa_last Tp hK hj τ i hi
  show 1 ≤ ofGaps (lGapP D (kaR Tp hK j) Tp.TO Tp.nWn τ) i
  rw [ofGaps_last _ _ hn]
  unfold lGapP
  rw [if_neg hn]
  have hp : (0 : ℤ) < (WeightAlgebra.Tp D j Tp.TO : ℤ) := by unfold WeightAlgebra.Tp; push_cast; omega
  rw [Int.fdiv_eq_ediv_of_nonneg _ hp.le]
  have h1 : ((Tp.Dp : ℤ) + 2) * Tp.nWn + 2 * D.R.r ≤ Tp.TO := by exact_mod_cast Tp.TO_nW
  have h40 : 40 * ((Tp.Dp : ℤ) + 2) ≤ Tp.TO := by exact_mod_cast Tp.TO_40
  have : (1 : ℤ) ≤ (((kaR Tp hK j).aP τ i : ℤ) - ((WeightFamilies.dimY D j : ℤ) + 2) * Tp.nWn - 2 * D.R.r) / (WeightAlgebra.Tp D j Tp.TO : ℤ) := by
    rw [Int.le_ediv_iff_mul_le hp]
    unfold WeightAlgebra.Tp
    rw [dimY_eq Tp hj]
    push_cast
    nlinarith
  omega
end GlobalTheory.DepthBoundProbe
