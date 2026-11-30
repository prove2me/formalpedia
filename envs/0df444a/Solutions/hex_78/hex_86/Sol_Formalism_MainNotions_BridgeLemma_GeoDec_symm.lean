-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.GeoDec.symm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T07:38:51.970555+00:00
-- url     : https://prove2.me/submissions/4f5f2bcb-f7ee-4da8-ba7b-a7114872625a

import Definitions.hex_bf.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CellDef
import Definitions.hex_ec.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals
import Definitions.hex_55.hex_60.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CellGeo

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.MainNotions.S Formalism.BasicNotions Matrix
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T T' : E} {j : ℕ}
namespace Formalism.MainNotions.BridgeLemma
namespace GeoDec
theorem _root_.solution {F : FlagG S r T} {F' : FlagG S r T'} {hj : j ≤ r + 1} {A A' : Matrix (Fin j) (Fin j) E}
    {Y : S.V →ₗ[E] S.V} (h : GeoDec F F' hj A A' Y) : GeoDec F' F hj A' A Y := by
  unfold GeoDec at h ⊢
  intro y
  obtain ⟨α, β, h1, h2, h3⟩ := h y
  exact ⟨β, α, by rw [h1, add_comm], h3, h2⟩
end GeoDec
end Formalism.MainNotions.BridgeLemma
