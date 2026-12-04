-- Prove2me | solution 1 for Formalism.L2.SG.Pf.ProdEP2Core.idxRatio_conj_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T09:49:46.511481+00:00
-- url     : https://prove2.me/submissions/5c533bb0-8df1-4382-bb91-aa4961ef0ff4

import Mathlib
import Definitions.hex_c5.hex_a3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_IndexCocycleOrbits_IdxCocycle
import Definitions.hex_b5.hex_50.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_IdxRatioConjSub
import Theorems.hex_60.hex_db.Thm_Formalism_L2_SG_Pf_ProdEP2Core_cj_le
import Theorems.hex_20.hex_7a.Thm_Formalism_L2_SG_Pf_ProdEP2Core_cj_self
import Theorems.hex_79.hex_cd.Thm_Formalism_L2_SG_Pf_ProdEP2Core_relIndex_cj
import Theorems.hex_8b.hex_b4.Thm_Formalism_L2_SG_Pf_ProdEP2Core_idxRatio_self
import Theorems.hex_00.hex_13.Thm_Formalism_L2_SG_Pf_IndexCocycleOrbits_idxCocycle


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.ProdEP2Core
open Formalism.L2.SG.Pf.IndexCocycleOrbits
variable {G : Type} [Group G]
namespace Formalism.L2.SG.Pf.ProdEP2Core
theorem _root_.solution (A B B' : Subgroup G) (s : G) (hBA : B ≤ A) (hAB' : A ≤ B') (hs : s ∈ B')
    (hfin : B.relIndex B' ≠ 0) : IdxRatio A (cj s B) = (B.relIndex A : ℝ) := by
  have hmul : B.relIndex A * A.relIndex B' = B.relIndex B' := Subgroup.relIndex_mul_relIndex B A B' hBA hAB'
  have hBA0 : B.relIndex A ≠ 0 := fun h => hfin (by rw [← hmul, h, zero_mul])
  have hAB0 : A.relIndex B' ≠ 0 := fun h => hfin (by rw [← hmul, h, mul_zero])
  have hB'eq : cj s B' = B' := cj_self hs
  have hA'le : cj s A ≤ B' := hB'eq ▸ cj_le hAB'
  have hA'idx : (cj s A).relIndex B' = A.relIndex B' := by
    rw [← relIndex_cj s A B', hB'eq]
  have e1 := idxCocycle G A (cj s B) (cj s A) (cj_le hBA) (by rw [relIndex_cj]; exact hBA0)
  have e2 := idxCocycle G A (cj s A) B' hA'le (by rw [hA'idx]; exact hAB0)
  have e3 := idxCocycle G A A B' hAB' hAB0
  rw [idxRatio_self] at e3
  rw [hA'idx, ← e3] at e2
  rw [e1, e2, relIndex_cj, mul_one]
end Formalism.L2.SG.Pf.ProdEP2Core
