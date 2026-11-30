-- Prove2me | solution 1 for Formalism.L2.SG.Pf.conj_mem_isom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T18:51:53.697028+00:00
-- url     : https://prove2.me/submissions/0fdfaaa9-1786-4ccb-9c97-397940da8c2c

import Mathlib
import Definitions.hex_54.hex_84.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_Saturated
import Definitions.hex_b0.hex_03.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SaturatedPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef Formalism.L2.SG.Saturated
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
variable (β : S.V ≃ₗ[E] S.V) (hβ : β ∈ Formalism.HermitianLatticesTheory.isom S.hT)
include hβ
namespace Formalism.L2.SG.Pf
theorem _root_.solution (n : S.V ≃ₗ[E] S.V) :
    β * n * β⁻¹ ∈ Formalism.HermitianLatticesTheory.isom S.hT ↔ n ∈ Formalism.HermitianLatticesTheory.isom S.hT :=
  (Subgroup.mul_mem_cancel_right _ (Subgroup.inv_mem _ hβ)).trans (Subgroup.mul_mem_cancel_left _ hβ)
end Formalism.L2.SG.Pf
