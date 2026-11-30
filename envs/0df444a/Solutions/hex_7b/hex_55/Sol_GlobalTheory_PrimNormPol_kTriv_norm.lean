-- Prove2me | solution 1 for GlobalTheory.PrimNormPol.kTriv_norm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T09:13:21.26933+00:00
-- url     : https://prove2.me/submissions/cfd87db1-e591-447d-9ed1-cbe23e62fa71

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_56.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsGenOfMemChart
import Definitions.hex_90.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_LocGenOfTrivial
import Definitions.hex_a5.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSecImageNonzeroLocus
import Definitions.hex_6a.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsPrimitiveNormalisation
import Definitions.hex_ee.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_NormalisedPolarisation
import Theorems.hex_f8.hex_c8.Thm_GlobalTheory_PrimNormPol_cls_eq_one_of_mem_chart
import Theorems.hex_8f.hex_2b.Thm_P2M_GlobalTheory_PrimNormPol_eq_of_diff__eq_6844efa44dea
import Theorems.hex_6b.hex_a5.Thm_GlobalTheory_PrimNormPol_ptCls_one
import Theorems.hex_e2.hex_88.Thm_GlobalTheory_PrimNormPol_normCls_transl
import Theorems.hex_52.hex_df.Thm_GlobalTheory_PrimNormPol_exists_gen_translDiff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory GlobalTheory.PrimNormPol
open GlobalTheory.MulPull GlobalTheory.PrimNorm
variable {S : Scheme.{0}} {B : Over S} [GrpObj B] [IsCommMonObj B] {L : LB B.left}
namespace GlobalTheory.PrimNormPol
theorem _root_.solution (hL : L.IsLB) (hr : Out.Rigidified B L) (hK : Out.KTriv B L) (w : B ⟶ B)
    (hd : ∀ (T : Over S) (x y : T ⟶ B),
      diff₂ (fun q : T ⟶ B => normCls L w q.left) x y = diff₂ (ptCls L T) x y) :
    Out.KTriv B (cubeLB B ![𝟙 B, w] L) := by
  unfold Out.KTriv at hK ⊢
  intro R _ t x hx
  apply hK R t x
  intro p
  obtain ⟨V, hpV, c⟩ := hx p
  obtain ⟨i, hi⟩ : ∃ i, x.left p ∈ L.U i := by
    have hp : x.left p ∈ ⨆ i, L.U i := by
      rw [hL.cover]
      trivial
    exact TopologicalSpace.Opens.mem_iSup.1 hp
  refine ⟨V ⊓ x.left ⁻¹ᵁ L.U i, ⟨hpV, hi⟩, ?_⟩
  apply exists_gen_translDiff hL x
  intro Z ρ hρ
  exact eq_of_diff₂_eq (n := fun q : Z ⟶ B => normCls L w q.left) (m := ptCls L Z) (hd Z _ _)
    (normCls_transl hL w x V c (ρ ≫ fst _ B) (ρ ≫ snd _ B) (fun z => (hρ z).1))
    (normCls_transl hL w x V c (ρ ≫ fst _ B) 1 (fun z => (hρ z).1))
    (cls_eq_one_of_mem_chart hL _ i (fun z => (hρ z).2))
    (ptCls_one hL hr Z)
end GlobalTheory.PrimNormPol
