-- Prove2me | solution 1 for Formalism.L2.SG.PoincareInHH.Cut.poinc_left_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T19:18:22.536564+00:00
-- url     : https://prove2.me/submissions/c86bfba6-acd3-49be-8822-4573078fbc68

import Mathlib
import Definitions.hex_4c.hex_d1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_PoincareInHH
import Definitions.hex_a1.hex_fc.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_WuDecay
import Definitions.hex_5f.hex_68.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHCut
import Theorems.hex_11.hex_85.Thm_Formalism_L2_SG_PoincareInHH_Cut_poinc_indep
import Theorems.hex_d6.hex_d0.Thm_Formalism_L2_SG_PoincareInHH_Cut_transversal_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
open scoped InnerProductSpace TensorProduct Classical ENNReal NNReal
open Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.PoincareInHH Formalism.L2.SG.PoincareInHH.Cut
variable {G : Type*} [Group G]
namespace Formalism.L2.SG.PoincareInHH.Cut
theorem _root_.solution (Γ S : Subgroup G) (D : Set G) (hD : FoldBound.IsRightTransversal Γ S D)
    (Ph : G → ℂ) (hinv : ∀ s ∈ S, ∀ y, Ph (s * y) = Ph y) (γ : G) (hγ : γ ∈ Γ) (x : G) :
    PoincareSeriesSquareIntegrable.poinc D Ph (γ * x) = PoincareSeriesSquareIntegrable.poinc D Ph x := by
  have h1 := congrFun (poinc_indep Γ S _ D (transversal_mul Γ S D hD γ hγ) hD Ph hinv) x
  rw [← h1]
  unfold PoincareSeriesSquareIntegrable.poinc
  rw [← (Equiv.Set.image (fun d => d * γ) D (mul_left_injective γ)).tsum_eq]
  congr 1
  funext δ
  show Ph ((δ : G) * (γ * x)) = Ph ((δ : G) * γ * x)
  rw [mul_assoc]
end Formalism.L2.SG.PoincareInHH.Cut
