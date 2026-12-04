-- Prove2me | solution 1 for Formalism.L2.SG.Pf.LocUnramB.int_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T09:53:18.50043+00:00
-- url     : https://prove2.me/submissions/7b52f1a7-87f8-46d9-970f-8e69bebb9390

import Mathlib
import Definitions.hex_69.hex_43.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocModel
import Definitions.hex_83.hex_4f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LsDatumBCut
import Definitions.hex_eb.hex_c7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocalSplitTypeMixedSecond
import Definitions.hex_0b.hex_46.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocUnramB
import Theorems.hex_3b.hex_81.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_mul_mem
import Theorems.hex_40.hex_31.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Sm_mul_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.LocUnramB
open NumberField IsDedekindDomain ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups MeasureTheory
open Classical
variable {B : Type} [CommRing B] (R : Subring B) {n : ℕ}
namespace Formalism.L2.SG.Pf.LocUnramB
theorem _root_.solution {A A' : Matrix (Fin n) (Fin n) B} (h : ∀ i j, A i j ∈ R) (h' : ∀ i j, A' i j ∈ R) :
    ∀ i j, (A * A') i j ∈ R := fun i j => by
  rw [Matrix.mul_apply]; exact R.sum_mem fun k _ => R.mul_mem (h _ _) (h' _ _)
end Formalism.L2.SG.Pf.LocUnramB
