-- Prove2me | solution 1 for Formalism.L2.G.Cmp.mem_gamC_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T15:22:30.329435+00:00
-- url     : https://prove2.me/submissions/30ea5557-a1dc-4949-a234-69185cd4dcbd

import Definitions.hex_7f.hex_4a.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_CastGLSymmApply
import Definitions.hex_0c.hex_03.Def_Formalism_LocalToGlobal_GroupLattices_LevelGatherings_PtGComp
import Definitions.hex_e9.hex_90.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_ClsOrb
import Theorems.hex_ce.hex_71.Thm_Formalism_L2_G_Cmp_mem_map_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField IsDedekindDomain Matrix Formalism.UG Formalism.MainNotions.G
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Cmp
variable {R : Ranks} {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
    [StarRing E] [Algebra F E] {sp : Spaces R F E} {gp : Fin 2 → ℕ}
    {ι' : Type} [Fintype ι'] {hc : ι' → HCParam R} {C : ColumnChain R ι' hc} {A : ColumnsAtT R C}
    {clsLat : ∀ i, C.cls i → Submodule (𝓞 E) (sp.X i).V}
    {L : ColLevel R F E sp gp C A clsLat} {p nV : ℕ} {W Qq : Type} [CommRing W] [Field Qq] [Algebra W Qq]
namespace Formalism.L2.G.Cmp
theorem _root_.solution (y : GA sp) (γ : UJ (sp.cm.sig : E →+* E) sp.gram0) :
    γ ∈ gamC sp.cm.sig sp.gram0 (Formalism.L2.Herm.awayFrom₂ L p) (y : GL (Fin R.k) _) ↔ y⁻¹ * ratA sp γ * y ∈ KA' L p :=
  mem_map_conj (Formalism.L2.Herm.awayFrom₂ L p) (y : GL (Fin R.k) _) (bc (inclE (F := F) (FiniteAdeleRing (𝓞 F) F)) (γ : GL (Fin R.k) E))
end Formalism.L2.G.Cmp
