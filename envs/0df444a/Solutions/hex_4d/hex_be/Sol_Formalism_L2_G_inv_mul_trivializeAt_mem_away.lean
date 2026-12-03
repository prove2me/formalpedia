-- Prove2me | solution 1 for Formalism.L2.G.inv_mul_trivializeAt_mem_away
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T05:31:31.643629+00:00
-- url     : https://prove2.me/submissions/bf1a0105-ea8a-4ccc-8057-bea0b027239f

import Definitions.hex_83.hex_ad.Def_Formalism_LocalToGlobal_GroupLattices_LevelGatherings_FiniteClassSetOfLe
import Definitions.hex_c9.hex_ee.Def_Formalism_LocalToGlobal_GroupLattices_LevelGatherings_IdemMulCompl
import Theorems.hex_4b.hex_97.Thm_Formalism_L2_G_trivializeAt_component_of_notMem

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
open Formalism Formalism.L2 Formalism.L2.G
variable {R : Ranks} {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
    [StarRing E] [Algebra F E] {sp : Spaces R F E} {gp : Fin 2 → ℕ}
    {ι' : Type} [Fintype ι'] {hc : ι' → HCParam R} {C : ColumnChain R ι' hc} {A : ColumnsAtT R C}
    {clsLat : ∀ i, C.cls i → Submodule (𝓞 E) (sp.X i).V}
namespace Formalism.L2.G
theorem _root_.solution (L : ColLevel R F E sp gp C A clsLat) (p : ℕ)
    (y : UPts sp.cm.sig sp.gram0 (FiniteAdeleRing (𝓞 F) F)) :
    ((y⁻¹ * trivP sp p y : UPts sp.cm.sig sp.gram0 (FiniteAdeleRing (𝓞 F) F)) :
      GL (Fin R.k) (E ⊗[F] FiniteAdeleRing (𝓞 F) F)) ∈ Formalism.L2.Herm.awayFrom₂ L p := by
  unfold Formalism.L2.Herm.awayFrom₂
  refine Subgroup.mem_inf.mpr ⟨(y⁻¹ * trivP sp p y).2, ?_⟩
  refine Subgroup.mem_iInf.mpr fun v => Subgroup.mem_iInf.mpr fun hv => ?_
  rw [Subgroup.mem_comap, Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv, trivializeAt_component_of_notMem p y v hv,
    inv_mul_cancel]
  exact Subgroup.one_mem _
end Formalism.L2.G
