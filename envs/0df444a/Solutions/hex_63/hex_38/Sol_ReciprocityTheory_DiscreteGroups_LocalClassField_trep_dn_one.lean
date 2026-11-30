-- Prove2me | solution 1 for ReciprocityTheory.DiscreteGroups.LocalClassField.trep_dn_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T16:16:56.588014+00:00
-- url     : https://prove2.me/submissions/fb4a74d2-306f-4308-98ea-3b9a1e9e9037

import Mathlib
import Definitions.hex_dc.hex_0e.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecPairDefs
import Definitions.hex_72.hex_5f.Def_ReciprocityTheory_GroupCohomology_ComapZeroCoboundariesEqBot
import Definitions.hex_52.hex_e7.Def_ReciprocityTheory_GroupCohomology_DEqZeroOfMemB
import Definitions.hex_3e.hex_fe.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecPairA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.DiscreteGroups ReciprocityTheory.DiscreteGroups.LocalClassField
open _root_.Neutral.B1 ReciprocityTheory.Coh Function
variable {p : ℕ} [Fact p.Prime] {K : IntermediateField ℚ_[p] (PadicAlgCl p)}
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
namespace ReciprocityTheory.DiscreteGroups.LocalClassField
theorem _root_.solution {R : Type} [CommRing R] (M : TRep R G) (f : (Fin 1 → G) → M.V) (v : Fin 2 → G) :
    ReciprocityTheory.Gal.dn M.rho 1 f v = M.rho (v 0) (f ![v 1]) - f ![v 0 * v 1] + f ![v 0] :=
  LowDeg.dn_one_apply M.rho f v
end ReciprocityTheory.DiscreteGroups.LocalClassField
