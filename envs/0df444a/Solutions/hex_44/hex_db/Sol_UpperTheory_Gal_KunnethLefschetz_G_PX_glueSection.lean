-- Prove2me | solution 1 for UpperTheory.Gal.KunnethLefschetz.G.PX.glueSection
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T11:05:06.167499+00:00
-- url     : https://prove2.me/submissions/9f2d0692-dd31-4970-9cff-5aafa110130c

import Mathlib
import Definitions.hex_dc.hex_32.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_EtaleCharts_FlatSectionExtension_ChartRange
import Definitions.hex_ff.hex_60.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_EtaleCharts_FlatSectionExtension_GlueSection
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6


section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC CrystallineSemistableComparison CrystallineSemistableComparison.Onto UpperTheory.Gal.KunnethLefschetz.G.PX
private theorem presheaf_map_map_eq_map {V : Scheme.{0}} {A B C : V.Opens} (i : B ⟶ A) (j : C ⟶ B)
    (k : C ⟶ A) (t : Γ(V, A)) :
    (V.presheaf.map j.op).hom ((V.presheaf.map i.op).hom t) = (V.presheaf.map k.op).hom t := by
  rw [← RingHom.comp_apply, ← CommRingCat.hom_comp, ← Functor.map_comp]
  rfl
end

set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC CrystallineSemistableComparison CrystallineSemistableComparison.Onto UpperTheory.Gal.KunnethLefschetz.G.PX
namespace UpperTheory.Gal.KunnethLefschetz.G.PX
theorem _root_.solution :
    ∀ {V : Scheme.{0}} (U : V → V.Opens) (_ : ∀ x, x ∈ U x) (s : ∀ x, Γ((U x : Scheme.{0}), ⊤)), (∀ (x y : V) {S : Scheme.{0}} (f : S ⟶ (U x : Scheme.{0})) (f' : S ⟶ (U y : Scheme.{0})), f ≫ (U x).ι = f' ≫ (U y).ι → f.appTop.hom (s x) = f'.appTop.hom (s y)) → ∃ s₀ : Γ(V, ⊤), ∀ x, (U x).ι.appTop.hom s₀ = s x := by
  intro V U hU s h
  have hcov : (⊤ : V.Opens) ≤ iSup U := fun x _ => TopologicalSpace.Opens.mem_iSup.mpr ⟨x, hU x⟩
  have compat : TopCat.Presheaf.IsCompatible V.sheaf.1 U (fun x => (U x).topIso.hom (s x)) := by
    intro x y
    have hc := h x y (V.homOfLE (inf_le_left : U x ⊓ U y ≤ U x)) (V.homOfLE inf_le_right)
      (by rw [Scheme.homOfLE_ι, Scheme.homOfLE_ι])
    rw [Scheme.homOfLE_appTop, Scheme.homOfLE_appTop] at hc
    have hc' := congrArg (U x ⊓ U y).topIso.hom.hom hc
    simp only [Scheme.Opens.topIso_hom] at hc'
    have ky : U x ⊓ U y ⟶ (U y).ι ''ᵁ ⊤ := homOfLE (inf_le_right.trans (U y).ι_image_top.ge)
    exact (presheaf_map_map_eq_map (V := V) (A := (U x).ι ''ᵁ ⊤) _ _
        (homOfLE (inf_le_left.trans (U x).ι_image_top.ge)) (s x)).trans
      ((presheaf_map_map_eq_map (V := V) (A := (U x).ι ''ᵁ ⊤) _ _ _ (s x)).symm.trans
        (hc'.trans (presheaf_map_map_eq_map (V := V) (A := (U y).ι ''ᵁ ⊤) _ _ ky (s y)))
        |>.trans (presheaf_map_map_eq_map (V := V) (A := (U y).ι ''ᵁ ⊤) _ _ ky (s y)).symm)
  obtain ⟨s₀, hs₀, -⟩ := V.sheaf.existsUnique_gluing' U ⊤ (fun x => homOfLE le_top) hcov _ compat
  refine ⟨s₀, fun x => ?_⟩
  have e := congrArg (U x).topIso.inv.hom (hs₀ x)
  rw [Iso.hom_inv_id_apply] at e
  rw [← e, Scheme.Opens.ι_appTop, Scheme.Opens.topIso_inv]
  exact (presheaf_map_map_eq_map (V := V) _ _ _ s₀).symm
end UpperTheory.Gal.KunnethLefschetz.G.PX
