-- Prove2me | solution 1 for Formalism.MainNotions.G.LatticeSystems.nt_lat_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T09:03:47.282346+00:00
-- url     : https://prove2.me/submissions/7c54b784-a707-4a11-8ab9-58cf7a57d80d

import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_cb.hex_46.Def_Formalism_SharpRestriction_GrowthBounds_SelectionLemmas
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.LatticeSystems
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.G0
variable {p : ℕ}
variable {W Qq : Type} [CommRing W] [Field Qq] [Algebra W Qq] {k : ℕ}
namespace Formalism.MainNotions.G.LatticeSystems
theorem _root_.solution (g : GL (Fin k) Qq) (A : Submodule W (Fin k → Qq)) (hA : IsLattice W A) :
    IsLattice W (A.map (nt_phi W g)) := by
  obtain ⟨h, hdet, rfl⟩ := hA
  refine ⟨(g : Matrix (Fin k) (Fin k) Qq) * h, ?_, ?_⟩
  · rw [Matrix.det_mul]
    exact ((Matrix.isUnit_iff_isUnit_det (g : Matrix (Fin k) (Fin k) Qq)).1 (Units.isUnit g)).mul hdet
  · unfold colSpan
    rw [Submodule.map_span, ← Set.range_comp]
    congr 2
end Formalism.MainNotions.G.LatticeSystems
