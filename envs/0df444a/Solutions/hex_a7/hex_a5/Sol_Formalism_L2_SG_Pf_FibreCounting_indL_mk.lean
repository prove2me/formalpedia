-- Prove2me | solution 1 for Formalism.L2.SG.Pf.FibreCounting.indL_mk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T16:25:17.822152+00:00
-- url     : https://prove2.me/submissions/98f307e6-a2ec-4002-a32f-16c440beb910

import Mathlib
import Definitions.hex_3c.hex_eb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_SubMemOfIndQ
import Definitions.hex_bc.hex_8a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_OrthXflagMaps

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
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.FibreCounting
variable {D : D7} {T : D.host.E} (F0 : FlagG (VS D) D.R.rS T)
namespace Formalism.L2.SG.Pf.FibreCounting
theorem _root_.solution (f : (VS D).V →ₗ[D.host.E] (VS D).V) (hP : ∀ y ∈ perpS (VS D) F0.X, f y ∈ perpS (VS D) F0.X)
    (hX : ∀ y ∈ F0.X, f y ∈ F0.X) (x : perpS (VS D) F0.X) :
    indL F0 f hP hX (Submodule.Quotient.mk x) = Submodule.Quotient.mk ⟨f x, hP _ x.2⟩ := by
  unfold indL
  rw [Submodule.mapQ_apply]
  rfl
end Formalism.L2.SG.Pf.FibreCounting
