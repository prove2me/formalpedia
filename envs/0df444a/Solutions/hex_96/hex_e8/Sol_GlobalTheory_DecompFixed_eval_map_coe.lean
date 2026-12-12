-- Prove2me | solution 1 for GlobalTheory.DecompFixed.eval_map_coe
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T11:05:32.267064+00:00
-- url     : https://prove2.me/submissions/e77f5011-abf5-4e8f-ae3e-71afc4383166

import Mathlib
import Definitions.hex_5f.hex_d4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsChartMember
import Definitions.hex_7b.hex_04.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_FinalTheorems
import Definitions.hex_02.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsApproxIntegralClosure
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.DecompFixed
open Pointwise IsLocalRing Polynomial
variable {A B G : Type} [CommRing A] [CommRing B] [Algebra A B] [Group G] [Finite G]
  [MulSemiringAction G B] [SMulCommClass G A B]
namespace GlobalTheory.DecompFixed
theorem _root_.solution (q : Ideal B) (p : A[X]) (r : decompFixed A G q) :
    (((p.map (algebraMap A (decompFixed A G q))).eval r : decompFixed A G q) : B) =
      (p.map (algebraMap A B)).eval (r : B) := by
  rw [Polynomial.eval_map, Polynomial.eval_map]
  exact Polynomial.hom_eval₂ p (algebraMap A (decompFixed A G q))
    ((decompFixed A G q).val : decompFixed A G q →+* B) r
end GlobalTheory.DecompFixed
