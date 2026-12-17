-- Prove2me | solution 1 for GlobalTheory.CovHtCmp.compVol_le_volL_deep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T16:42:12.69605+00:00
-- url     : https://prove2.me/submissions/77d27ca1-6073-4849-9823-59b47211e083

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_96.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecZEqZeroOfGenVal
import Definitions.hex_2d.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEltPrescribedValuationsBalancedArchimedeanStatement
import Definitions.hex_06.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightAbsEntrySumNonneg
import Theorems.hex_28.hex_8f.Thm_GlobalTheory_CovHtCmp_compVol_le_volL
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal Classical
open GlobalTheory GlobalTheory.CovHtCmp
namespace GlobalTheory.CovHtCmp
theorem _root_.solution : ∀ (D : D7) (T : Core D) (j : ℕ) (Y : Deep T j) (e : ℕ) (o : ℝ), Y.Good e o → 2 < Module.finrank ℚ D.host.E / 2 → HTCmp Y.d.Xo₂ Y.d.c₂ → ∀ (Z : Comp Y.d.Xo₂ Y.d.c₂) (u u' : GlobalTheory.AllWt.Weight (T.Q.Dw j)) (cc B t ε : ℝ), Mult Y.U (xiR D) (fun _ => D.sp.W j) Y.dict Z u u' cc → 0 < ε → compVol Y.U (xiR D) 8 (mixVals Y.d.Xo₂ Y.d.c₂ B) Z (wtOf (T.Q.Dw j) u' 0) t ≤ volL Y.U (xiR D) (fun _ => D.sp.W j) Y.dict 8 Z (wtOf (T.Q.Dw j) u 0) (t + cc + htCost Y.d.l₂ B * GlobalTheory.CovHt.l1 u' + ε) :=
  fun _ _ _ Y _ _ _ _ hc Z u u' cc B t ε hM hε => compVol_le_volL Y.U _ _ Y.dict hc Z u u' cc B t ε hM hε
end GlobalTheory.CovHtCmp
