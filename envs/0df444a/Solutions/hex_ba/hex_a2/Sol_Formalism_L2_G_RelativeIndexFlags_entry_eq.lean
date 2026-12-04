-- Prove2me | solution 1 for Formalism.L2.G.RelativeIndexFlags.entry_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T18:50:03.164544+00:00
-- url     : https://prove2.me/submissions/83f8cafe-fb02-4078-9a42-13f156815ed8

import Definitions.hex_6d.hex_12.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PRLocV
import Definitions.hex_f0.hex_50.Def_Formalism_LocalToGlobal_GroupLattices_LevelCharts_SelfDualPI
import Definitions.hex_c0.hex_2e.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_IntSplitOf
import Definitions.hex_25.hex_c3.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LocIdFr
import Definitions.hex_81.hex_cf.Def_Formalism_SharpRestriction_GrowthBounds_IntegralWeylLatticeSpan_LatSOfLocBasis

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.RelativeIndexFlags
open Formalism.BasicNotions Formalism.L2.Forms NumberField IsDedekindDomain Matrix Formalism.UG
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}
namespace Formalism.L2.G.RelativeIndexFlags
theorem _root_.solution {R : Type} [CommRing R] (M : Matrix (Fin n) (Fin n) R) (a b : Fin n) :
    M a b = (M *ᵥ Pi.single b 1) a := by
  rw [Matrix.mulVec_single_one]; rfl
end Formalism.L2.G.RelativeIndexFlags
