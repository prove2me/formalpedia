-- Prove2me | solution 1 for Formalism.BasicNotions.CmpTie.crystalline_deRham_inclusion_compat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T09:57:44.34469+00:00
-- url     : https://prove2.me/submissions/570f453c-a007-4ac1-b936-a33a3f5446fb

import Definitions.hex_9a.hex_55.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_CrystallineComparison_CFDefs
import Definitions.hex_da.hex_31.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_CrystallineComparison_CFIncl
import Theorems.hex_9d.hex_64.Thm_Formalism_BasicNotions_CmpTie_Incl_incl_F


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.CmpTie
open Formalism.BasicNotions Formalism.BasicNotions.Loc
open scoped Formalism.Per
variable (l : ℕ) [Fact l.Prime]
set_option maxRecDepth 20000
namespace Formalism.BasicNotions.CmpTie
theorem _root_.solution : ∀ f : Per.Bcris l →+* Per.BdR l,
    Per.IsCrisDR l f ↔ Per6.IsCrisDR l (((equivDeRham l).toRingHom.comp f).comp (equivCrystalline l).symm.toRingHom) := by
  intro f
  have e : Per.IsCrisDR l f ↔ Incl.IsCrisDRF (p := l) (R := Cmp6.OC l) f :=
    ⟨fun h => ⟨h.on0, h.bdd⟩, fun h => ⟨h.on0, h.bdd⟩⟩
  rw [e]
  exact Incl.incl_F l f
end Formalism.BasicNotions.CmpTie
