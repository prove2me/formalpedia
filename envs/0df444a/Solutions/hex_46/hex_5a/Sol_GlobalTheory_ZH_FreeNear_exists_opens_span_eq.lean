-- Prove2me | solution 1 for GlobalTheory.ZH.FreeNear.exists_opens_span_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T06:53:36.956321+00:00
-- url     : https://prove2.me/submissions/6768be1c-dc23-4032-af98-d2a587c9b45f

import Mathlib
import Definitions.hex_00.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ArithBase
import Definitions.hex_e9.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsBasisAdaptedToIdempotents
import Definitions.hex_28.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsBasisLatticeNear
import Theorems.hex_0e.hex_55.Thm_GlobalTheory_ZH_FreeNear_isOpen_setOf_mem_span

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
open Classical
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.FreeNear
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] (M : RatModel o Ω)
namespace GlobalTheory.ZH.FreeNear
theorem _root_.solution {J I : Type} [Fintype I] (b : I → J → Ω) (V : Set (J → Ω)) (hV : V.Finite)
    (hb : Set.range b ⊆ V) (z : M.Z) (hz : ∀ v ∈ V, v ∈ Submodule.span (M.O z) (Set.range b)) :
    ∃ W : M.Z.Opens, z ∈ W ∧ ∀ x ∈ W, Submodule.span (M.O x) V = Submodule.span (M.O x) (Set.range b) := by
  refine ⟨⟨⋂ v ∈ V, {x : M.Z | v ∈ Submodule.span (M.O x) (Set.range b)},
    hV.isOpen_biInter fun v _ => isOpen_setOf_mem_span M b v⟩, Set.mem_iInter₂.2 hz, fun x hx => ?_⟩
  exact le_antisymm (Submodule.span_le.2 fun v hv => Set.mem_iInter₂.1 hx v hv) (Submodule.span_mono hb)
end GlobalTheory.ZH.FreeNear
