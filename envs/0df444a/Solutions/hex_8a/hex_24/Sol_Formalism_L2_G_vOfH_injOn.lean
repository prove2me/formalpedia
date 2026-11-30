-- Prove2me | solution 1 for Formalism.L2.G.vOfH_injOn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T08:56:46.448903+00:00
-- url     : https://prove2.me/submissions/a56d8039-4733-4a1c-8756-6e95a3bea25f

import Definitions.hex_c0.hex_df.Def_Formalism_LocalToGlobal_GroupLattices_LevelGatherings_SecPsiMulPow
import Definitions.hex_e4.hex_06.Def_Formalism_SharpRestriction_InertJacobiLevels_VVEqEmptyOfNotIsResidueClassZero
import Definitions.hex_83.hex_13.Def_Formalism_LocalToGlobal_GroupLattices_CloudFilling_ExistsPowOrbRep
import Theorems.hex_fa.hex_b5.Thm_Formalism_L2_G_bsH_idem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
namespace Formalism.L2.G
open Formalism.BasicNotions Formalism.FrobeniusOrbits Formalism.MainNotions.G
section Generic
variable {G : Type} [Group G] [Finite G] [OrbSec G] (z : G)
end Generic
private theorem bsH_eq_of_vOfH_eq (φ : Formalism.HC.Frame) (h x y : φ.A) (hxy : vOfH φ h x = vOfH φ h y) :
    bsH φ h x = bsH φ h y := by
  unfold bsH
  rw [hxy]
end Formalism.L2.G
end
end

set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G
open Formalism.BasicNotions Formalism.FrobeniusOrbits Formalism.MainNotions.G
namespace Formalism.L2.G
theorem _root_.solution (φ : Formalism.HC.Frame) (h : φ.A) : Set.InjOn (vOfH φ h) (Set.range (bsH φ h)) := by
  rintro _ ⟨t1, rfl⟩ _ ⟨t2, rfl⟩ he
  calc bsH φ h t1 = bsH φ h (bsH φ h t1) := (bsH_idem φ h t1).symm
    _ = bsH φ h (bsH φ h t2) := bsH_eq_of_vOfH_eq φ h _ _ he
    _ = bsH φ h t2 := bsH_idem φ h t2
end Formalism.L2.G
