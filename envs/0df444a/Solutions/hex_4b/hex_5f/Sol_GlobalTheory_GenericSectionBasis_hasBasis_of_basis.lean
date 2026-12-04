-- Prove2me | solution 1 for GlobalTheory.GenericSectionBasis.hasBasis_of_basis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T10:05:48.82156+00:00
-- url     : https://prove2.me/submissions/1ff5bfb3-d06a-40a0-8420-ee2836547436

import Mathlib
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_b2.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsGeneratorOfBasis
import Definitions.hex_87.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsSecKIsUnit
import Definitions.hex_64.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_HasBasisOfBasis
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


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
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.GenericSectionBasis
variable {F : Type} [Field F] (P : PolAV (Spec (CommRingCat.of F))) (k : ℕ)
namespace GlobalTheory.GenericSectionBasis
theorem _root_.solution (q : Sp F ⟶ Sp F) (hq : q = 𝟙 _) {n : ℕ}
    (β : Fin n → LB.Sec (LPow P.A P.L k (Over.mk q)))
    (hli : LinearIndependent Γ((Over.mk q).left, ⊤) (fun i => (SecM.ofSec P.A (β i) : SecM P.A P.L k (Over.mk q))))
    (hsp : Submodule.span Γ((Over.mk q).left, ⊤)
      (Set.range fun i => (SecM.ofSec P.A (β i) : SecM P.A P.L k (Over.mk q))) = ⊤) :
    HasBasis (LB.LinComb P.L (K := Fin 1) (fun _ => 𝟙 P.A.left) (fun _ => (k : ℤ))) P.A.hom n := by
  subst hq
  let u : P.A ⟶ Over.mk (𝟙 (Sp F)) := Over.homMk P.A.hom (Category.comp_id _)
  have hw : (snd (Over.mk (𝟙 (Sp F))) P.A).left ≫ P.A.hom = (fst (Over.mk (𝟙 (Sp F))) P.A).left :=
    (Over.w (snd (Over.mk (𝟙 (Sp F))) P.A)).trans
      ((Over.w (fst (Over.mk (𝟙 (Sp F))) P.A)).symm.trans (Category.comp_id _))
  have hu : snd (Over.mk (𝟙 (Sp F))) P.A ≫ u = fst (Over.mk (𝟙 (Sp F))) P.A := Over.OverMorphism.ext hw
  have e₁ : lift u (𝟙 P.A) ≫ snd (Over.mk (𝟙 (Sp F))) P.A = 𝟙 _ := lift_snd _ _
  have e₂ : snd (Over.mk (𝟙 (Sp F))) P.A ≫ lift u (𝟙 P.A) = 𝟙 _ := by
    rw [comp_lift, hu, Category.comp_id, lift_fst_snd]
  have e₃ : lift u (𝟙 P.A) ≫ fst (Over.mk (𝟙 (Sp F))) P.A = u := lift_fst _ _
  refine HasBasis.pull P.isLB (φ := fun _ : Fin 1 => (snd (Over.mk (𝟙 (Sp F))) P.A).left)
    (lift u (𝟙 P.A)).left (snd (Over.mk (𝟙 (Sp F))) P.A).left
    (congrArg CommaMorphism.left e₂) (congrArg CommaMorphism.left e₁) (fun _ => congrArg CommaMorphism.left e₁)
    (fst (Over.mk (𝟙 (Sp F))) P.A).left _ (congrArg CommaMorphism.left e₃) ⟨β, fun s => ?_⟩
  have bij := ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of F)).inv
  have key : ∀ c : Fin n → F, IsComb (fst (Over.mk (𝟙 (Sp F))) P.A).left β c s ↔
      ∑ i, (show Γ((Over.mk (𝟙 (Sp F))).left, ⊤) from (Scheme.ΓSpecIso (CommRingCat.of F)).inv.hom (c i)) •
        (SecM.ofSec P.A (β i) : SecM P.A P.L k (Over.mk (𝟙 (Sp F)))) = SecM.ofSec P.A s := fun c => by
    rw [Subtype.ext_iff, Submodule.coe_sum, funext_iff]
    refine forall_congr' fun j => ?_
    rw [Finset.sum_apply]
    exact eq_comm
  obtain ⟨r, hr⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 (hsp.ge (Submodule.mem_top (x := SecM.ofSec P.A s)))
  choose c hc using fun i => bij.2 (r i)
  obtain rfl : (fun i => (Scheme.ΓSpecIso (CommRingCat.of F)).inv.hom (c i)) = r := funext hc
  refine ⟨c, (key c).2 hr, fun c' hc' => funext fun i => bij.1 ?_⟩
  exact Fintype.linearIndependent_iffₛ.1 hli _ _ (((key c').1 hc').trans hr.symm) i
end GlobalTheory.GenericSectionBasis
