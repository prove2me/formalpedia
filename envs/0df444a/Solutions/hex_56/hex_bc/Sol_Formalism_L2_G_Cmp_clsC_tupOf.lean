-- Prove2me | solution 1 for Formalism.L2.G.Cmp.clsC_tupOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T15:43:33.11761+00:00
-- url     : https://prove2.me/submissions/5d097bb1-6452-4d11-8a66-3956e7928426

import Definitions.hex_e9.hex_90.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_ClsOrb
import Definitions.hex_fc.hex_8a.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_ClsMain
import Theorems.hex_9c.hex_7b.Thm_Formalism_L2_G_Cmp_gOf_spec
import Theorems.hex_27.hex_53.Thm_Formalism_L2_G_Cmp_clsC_eq
import Theorems.hex_bd.hex_e7.Thm_Formalism_L2_G_Cmp_prP_repP
import Theorems.hex_fd.hex_c0.Thm_Formalism_L2_G_Cmp_Fib_cls_iff
import Theorems.hex_3b.hex_cd.Thm_Formalism_L2_G_Cmp_tupOf_eq_iff
import Theorems.hex_fd.hex_f4.Thm_Formalism_L2_G_Cmp_tupOf_lat
import Theorems.hex_b4.hex_2c.Thm_Formalism_L2_G_repP_mk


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
theorem _root_.solution (I : LocId L p nV W Qq) (hdet : IsUnit sp.gram0.det) (hk : m + 1 = R.k) (hH : HypAtP I) (i : compL L p)
    (g : Fin nV → GL (Fin (m + 1)) Qq) :
    clsC I hdet hk i (tupOf W g) = Fib.mkC (HA sp) (KA L) (repP L p i * jQ I hdet hk g) := by
  rw [clsC_eq]
  refine ((fibP I hdet hk hH).cls_iff (HA sp) (repP L p) (repP_mk L p) (prP_repP I hk) i i _ _).2
    ⟨rfl, 1, Subgroup.one_mem _, ?_, ?_⟩
  · rw [mul_one, inv_mul_cancel]
    exact Subgroup.one_mem _
  · show g⁻¹ * (prP I hk 1 * gOf (tupOf W g)) ∈ _
    rw [map_one, one_mul, ← tupOf_eq_iff]
    exact (gOf_spec (tupOf W g) (tupOf_lat W g)).symm
end Formalism.L2.G.Cmp
