-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.levU
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T12:47:51.816361+00:00
-- url     : https://prove2.me/submissions/6f5c2ccc-7da7-4d85-a276-f5f09a60624c

import Definitions.hex_4f.hex_9c.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_KLettersDegEven
import Definitions.hex_83.hex_24.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_SegmentChainDegreeEven
import Theorems.hex_e0.hex_9a.Thm_Formalism_MainNotions_ColumnSystems_Pf_lev_deg
import Theorems.hex_4a.hex_39.Thm_Formalism_MainNotions_ColumnSystems_Pf_chain_deg_U
import Theorems.hex_aa.hex_b3.Thm_Formalism_MainNotions_ColumnSystems_Pf_jE_top

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G Function
variable {s r : ℕ}
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution (p : ℕ) (S : SegData s) (aTop : Fin s → ℕ) (aPlus : ℕ) (m : ℝ) (b : SegBlock s r)
    (jl : Fin S.t → ℕ) (jp : ℕ) :
    ((blockData p S aTop aPlus m b).lettersAt jl jp).deg ⟨2 * s, by omega⟩ = b.oPlus - jp := by
  rw [lev_deg, chain_deg_U p S aTop b ⟨2 * s, by omega⟩ rfl]
  have h1 : (⟨2 * s, by omega⟩ : Fin (2 * s + 1)).val / 2 = s := by
    show 2 * s / 2 = s
    omega
  have h2 : (⟨2 * s, by omega⟩ : Fin (2 * s + 1)).val = 2 * s := rfl
  rw [h1, if_pos h2, jE_top, Nat.sub_zero]
end Formalism.MainNotions.ColumnSystems.Pf
