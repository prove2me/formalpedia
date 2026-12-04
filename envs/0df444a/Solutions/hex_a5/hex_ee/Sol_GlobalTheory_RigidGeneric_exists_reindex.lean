-- Prove2me | solution 1 for GlobalTheory.RigidGeneric.exists_reindex
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T22:34:34.306083+00:00
-- url     : https://prove2.me/submissions/45f71887-2242-4258-8a91-9f200fd5116b

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_9b.hex_69.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AgreeOfCore
import Definitions.hex_0e.hex_77.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DataRigidTorsionOfDataRigid
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_60.hex_17.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SecEqZeroAndHomEqOfThickenings
import Definitions.hex_67.hex_be.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IntegralSectionsCorrespond
import Definitions.hex_8b.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_PolAVNonzeroLocusCoverAffine
import Definitions.hex_5a.hex_67.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsGenericFibreIsoOfCompatibleThickenings
import Theorems.hex_95.hex_7c.Thm_GlobalTheory_RigidGeneric_mem_ch
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_a8.hex_3d.Thm_GlobalTheory_SectionRingIso_mem_ch
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull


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
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.RigidGeneric
open GlobalTheory.SecRingIso ReciprocityTheory.ChartRestriction.G.DVR
variable {X X' X'' Z : Scheme.{0}} {L : LB X} {L' : LB X'} {L'' : LB X''} {F : X' ⟶ X} {F' : X'' ⟶ X'} {k n m : ℕ}
namespace GlobalTheory.RigidGeneric
theorem _root_.solution (s : H0 (L.pull F) k) :
    ∃ t : LB.Sec (LB.LinComb L (K := Fin 1) (fun _ => F) (fun _ => (k : ℤ))),
      ∀ (Z : Scheme.{0}) (r : Z ⟶ X') (z : Z) (j : L.ι), F (r z) ∈ L.U j →
        gs r z (LB.wchart L (fun _ : Fin 1 => F) (fun _ => j)) (t.f fun _ => j) = sw r z s (fun _ => j) := by
  have le : ∀ j : Fin 1 → L.ι, LB.wchart L (fun _ : Fin 1 => F) j ≤ ch (L.pull F) (fun _ _ => j 0) := fun j x hx =>
    mem_ch (L := L.pull F) (mem_pull.2 (Set.mem_iInter.1 hx 0))
  refine ⟨LBGerm.secOfGerm (M := LB.LinComb L (K := Fin 1) (fun _ => F) (fun _ => (k : ℤ)))
    (fun j => (X'.presheaf.map (homOfLE (le j)).op).hom (fn s _)) fun y i j hi hj => ?_,
    fun Z r z j hj => gs_res r z (le _) (Set.mem_iInter.2 fun _ => hj) _⟩
  refine (gs_res (𝟙 X') y (le i) hi _).trans (Eq.trans ?_ (congrArg₂ (· * ·) (congrArg Units.val
    (gm_linComb L (fun _ : Fin 1 => F) _ (𝟙 X') y i j hi hj)) (gs_res (𝟙 X') y (le j) hj _)).symm)
  refine (sec_trans s (𝟙 X') y (le i hi) (le j hj)).trans (congrArg₂ (· * ·) (congrArg Units.val ?_) rfl)
  refine (Fin.prod_univ_one _).trans (Eq.trans ?_ (Fin.prod_univ_one _).symm)
  exact congrArg (· ^ (k : ℤ)) ((gm_pull_g L F (𝟙 X' ≫ 𝟙 X') y (fun _ => i 0) (fun _ => j 0)
    (mem_pull.2 (Set.mem_iInter.1 hi 0)) (mem_pull.2 (Set.mem_iInter.1 hj 0))).trans (by rw [Category.comp_id]))
end GlobalTheory.RigidGeneric
