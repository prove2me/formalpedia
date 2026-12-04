-- Prove2me | solution 1 for Formalism.L2.SG.Pf.qEquiv_mk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T09:47:22.571154+00:00
-- url     : https://prove2.me/submissions/126568c1-b459-47aa-a662-c80f7a78418e

import Definitions.hex_69.hex_cb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_Corank
import Definitions.hex_6f.hex_4f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_FlagVectorMemLocalization
import Definitions.hex_19.hex_23.Def_Lemmata_GeneralBFactThirdForm_Imports
import Definitions.hex_ee.hex_6e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ReHermitianCombinationNonpos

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
open NumberField Module
variable {E V : Type} [Field E] [NumberField E] [StarRing E] [AddCommGroup V] [Module E V]
  [FiniteDimensional E V] [Module (𝓞 E) V] [IsScalarTower (𝓞 E) E V]
namespace Formalism.L2.SG.Pf
theorem _root_.solution (δ : V ≃ₗ[E] V) (W X : Submodule E V) (hW : W.map (δ : V →ₗ[E] V) = W)
    (hX : X.map (δ : V →ₗ[E] V) = X) (w : W) :
    qEquiv δ W X hW hX (Submodule.Quotient.mk w) =
      Submodule.Quotient.mk ⟨δ w, (mem_of_map_eq hW _).2 w.2⟩ := rfl
end Formalism.L2.SG.Pf
