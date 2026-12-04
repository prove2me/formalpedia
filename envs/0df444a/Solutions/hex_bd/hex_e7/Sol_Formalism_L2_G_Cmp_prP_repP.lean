-- Prove2me | solution 1 for Formalism.L2.G.Cmp.prP_repP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T15:31:55.36216+00:00
-- url     : https://prove2.me/submissions/b5f2cae2-332a-428e-91e9-60f373bfe401

import Definitions.hex_e9.hex_90.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_ClsOrb
import Definitions.hex_fc.hex_8a.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_ClsMain
import Theorems.hex_00.hex_aa.Thm_Formalism_L2_G_repP_over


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
    {L : ColLevel R F E sp gp C A clsLat} {p nV n' : ℕ} {W Qq O Kf : Type} [CommRing W] [IsDomain W]
    [IsDiscreteValuationRing W] [Field Qq] [Algebra W Qq] [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf]
    [Algebra O Kf] {ι : Qq →+* Kf} {σ : Qq ≃+* Qq} {j : W →+* O} {w : O} {m : ℕ}
namespace Formalism.L2.G.Cmp
theorem _root_.solution (I : LocId L p nV W Qq) (hk : m + 1 = R.k) (i : compL L p) : prP I hk (repP L p i) = 1 := by
  funext v
  rw [prP_apply, repP_over L p i (I.plc v) (I.pl v).2, map_one, map_one]
  rfl
end Formalism.L2.G.Cmp
