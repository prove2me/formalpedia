-- Prove2me | solution 1 for GlobalTheory.LevActs.mono_spMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T02:17:12.529627+00:00
-- url     : https://prove2.me/submissions/d0dc3a97-6745-49a8-b9fc-10964203d97f

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6a.hex_f4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Splits
import Definitions.hex_42.hex_3e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GtBaseChangeSt
import Definitions.hex_92.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_AuxiliaryInertOddPrime
import Definitions.hex_c4.hex_6b.Def_Development_AbelianVarietyTheory_Statements_HeckeInFamilies_GenericMemChart
import Definitions.hex_84.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_OpenImmersionCompStructureEqGeneric
import Definitions.hex_a5.hex_22.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_MapToUniversalObjectUnique
import Definitions.hex_00.hex_00.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSimilitudeOfAutModLevelIdeal
import Definitions.hex_ab.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsObjTwistBySimilitude
import Definitions.hex_36.hex_49.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsReducedIsNormalSchemeIsLocallyNoetherianOfSmoo
import Definitions.hex_7b.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LevelAutActsOnRaisedModel
import Theorems.hex_ce.hex_60.Thm_GlobalTheory_AmpleLocal_Sc_mul
import Theorems.hex_84.hex_5b.Thm_GlobalTheory_UU_IsWt_add
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_32.hex_da.Thm_GlobalTheory_UU_IsWt_mul
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct Pointwise
open GlobalTheory.Models
open GlobalTheory GlobalTheory.LevActs
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
namespace GlobalTheory.LevActs
theorem _root_.solution {l : Level H} (hA : l.A = 1) {S : ℕ} (β : RZ H S 1 →+* KA l)
    (hβ : IsInc (RZ H S 1).subtype (KA l).val.toRingHom β) : Mono (spMap β) := by
  have : Epi (CommRingCat.ofHom β) := by
    refine ⟨fun {R} f g h => ?_⟩
    have h' : ∀ x, f.hom (β x) = g.hom (β x) := fun x => congrArg (fun k => k.hom x) h
    have hw : ∀ (x : ℂ) (hx : x ∈ RZ H S 1) (hx' : x ∈ KA l), f.hom ⟨x, hx'⟩ = g.hom ⟨x, hx'⟩ := fun x hx hx' => by
      have : β ⟨x, hx⟩ = ⟨x, hx'⟩ := Subtype.ext (hβ ⟨x, hx⟩)
      rw [← this, h']
    ext ⟨x, hx⟩
    change (⟨x, hx⟩ : KA l) ∈ RingHom.eqLocusField f.hom g.hom
    induction hx using IntermediateField.adjoin_induction with
    | mem x hx =>
      refine hw x ?_ _
      rcases hx with rfl | rfl
      · have h2 : (1 + H.rt0) / 2 ∈ RZ H S 1 := Subring.subset_closure (Or.inl rfl)
        convert sub_mem (add_mem h2 h2) (one_mem _) using 1
        ring
      · rw [hA]
        exact Subring.subset_closure (Or.inr (Or.inr rfl))
    | algebraMap q => exact SubfieldClass.ratCast_mem (RingHom.eqLocusField f.hom g.hom) q
    | add x y hx hy ihx ihy => exact add_mem ihx ihy
    | inv x hx ih => exact inv_mem ih
    | mul x y hx hy ihx ihy => exact mul_mem ihx ihy
  exact inferInstanceAs (Mono (Scheme.Spec.map (CommRingCat.ofHom β).op))
end GlobalTheory.LevActs
