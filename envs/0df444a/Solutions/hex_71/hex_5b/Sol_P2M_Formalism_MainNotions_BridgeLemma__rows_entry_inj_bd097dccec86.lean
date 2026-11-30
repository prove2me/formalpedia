-- Prove2me | solution 1 for P2M_Formalism_MainNotions_BridgeLemma__rows_entry_inj_bd097dccec86
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T08:04:30.692615+00:00
-- url     : https://prove2.me/submissions/82046c59-210c-480e-abcf-560d49ba6a4b

import Definitions.hex_8f.hex_06.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsDef
import Definitions.hex_70.hex_1d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsSiz
import Theorems.hex_f4.hex_e3.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_rhoF_pos_ae2191b27c4a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma₂
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.HermitianLatticeCounting Formalism.MainNotions.BridgeLemma
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace Formalism.MainNotions.BridgeLemma₂
theorem _root_.solution (hrd : 0 < D.host.rdE) (hf : 0 < D.R.f) (Z Z' : GramM D)
    (h : gramEntryFunction D Z = gramEntryFunction D Z') : Z = Z' := by
  have hc : 0 < Fintype.card D.what₂.Tau := by rw [D.what₂.card_Tau]; exact hf
  obtain ⟨τ⟩ := Fintype.card_pos_iff.1 hc
  refine Matrix.ext fun a b => ?_
  have h1 := congrFun (congrFun h (a, b)) τ
  unfold gramEntryFunction at h1
  have hne : (((rhoF D a * rhoF D b : ℝ)) : ℂ) ≠ 0 := by
    exact_mod_cast (mul_pos (rows_rhoF_pos hrd a) (rows_rhoF_pos hrd b)).ne'
  exact (embS D τ).injective (mul_left_cancel₀ hne h1)
end Formalism.MainNotions.BridgeLemma₂
