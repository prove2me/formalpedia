-- Prove2me | solution 1 for Formalism.MainNotions.G.ChF.det_mem_unitsOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T00:38:20.974652+00:00
-- url     : https://prove2.me/submissions/e3658585-0f56-4680-a2f2-0225dfa89524

import Definitions.hex_05.hex_29.Def_Formalism_SharpRestriction_GrowthBounds_IntegralWeylLatticeSpan_SelfDualCongr
import Definitions.hex_1f.hex_63.Def_Formalism_SharpRestriction_GrowthBounds_ChartRank_HypTwA
import Theorems.hex_da.hex_17.Thm_Formalism_MainNotions_G_ChF_det_mem_sub

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.ChF
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.L2.Forms NumberField IsDedekindDomain Matrix Formalism.UG Formalism.L2.G.Cmp Formalism.L2.G Formalism.L2.G.RelativeIndexFlags
open scoped TensorProduct
namespace Formalism.MainNotions.G.ChF
theorem _root_.solution {K : Type} [CommRing K] (O : Subring K) {n : ℕ} (g : GL (Fin n) K)
    (h : ∀ a b, (g : Matrix (Fin n) (Fin n) K) a b ∈ O) (h' : ∀ a b, ((g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) a b ∈ O) :
    Matrix.GeneralLinearGroup.det g ∈ unitsOf O :=
  ⟨det_mem_sub O _ h, by rw [← map_inv]; exact det_mem_sub O _ h'⟩
end Formalism.MainNotions.G.ChF
