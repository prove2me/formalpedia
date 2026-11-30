-- Prove2me | solution 1 for GroundTheory.Arith.SchemeCoh.exists_generatingSections
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T08:43:43.718795+00:00
-- url     : https://prove2.me/submissions/3f2d5f89-7a4b-49a5-9e68-266983b8dd67

import Mathlib
import Definitions.hex_99.hex_94.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_QcohLocal
import Definitions.hex_06.hex_c4.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_ModulesAbExact
import Definitions.hex_5d.hex_a7.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_Generation
import Theorems.hex_ab.hex_89.Thm_P2M_GroundTheory_Arith_SchemeCoh_freeHomEquiv_symm_app__Free_b4a87d1279e7
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
set_option maxSynthPendingDepth 1
namespace GroundTheory.Arith.SchemeCoh
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Limits
universe u
noncomputable section
variable {X : Scheme.{u}}
private lemma resF_comp (F : X.Modules) {U V W : X.Opens} (h₁ : V ≤ U) (h₂ : W ≤ V) (m : Γ(F, U)) :
    resF F h₂ (resF F h₁ m) = resF F (h₂.trans h₁) m := by
  change (F.presheaf.map (homOfLE h₂).op) ((F.presheaf.map (homOfLE h₁).op) m) =
    (F.presheaf.map (homOfLE (h₂.trans h₁)).op) m
  rw [← ConcreteCategory.comp_apply, ← F.presheaf.map_comp]
  rfl
end
end GroundTheory.Arith.SchemeCoh
end

set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Limits
universe u
noncomputable section
variable {X : Scheme.{u}}
namespace GroundTheory.Arith.SchemeCoh
theorem _root_.solution (F : X.Modules) [F.IsQuasicoherent] {ι : Type u}
    (V : ι → X.Opens) (hV : ∀ i, IsAffineOpen (V i)) (hcov : iSup V = ⊤)
    {κ : Type u} [Finite κ] (s : κ → Γ(F, ⊤))
    (hs : ∀ i, Submodule.span Γ(X, V i) (Set.range fun k => resF F (le_top : V i ≤ ⊤) (s k)) = ⊤) :
    ∃ σ : F.GeneratingSections, σ.IsFiniteType := by
  classical
  have := Fintype.ofFinite κ
  let t : κ → F.sections := fun k => globalSection F (s k)
  let π := F.freeHomEquiv.symm t
  have hsurj : Sheaf.IsLocallySurjective ((SheafOfModules.toSheaf X.ringCatSheaf).map π) := by
    constructor
    intro U m
    rw [Opens.mem_grothendieckTopology]
    intro x hxU
    have hx : x ∈ iSup V := by rw [hcov]; trivial
    obtain ⟨i, hxi⟩ := Opens.mem_iSup.1 hx
    obtain ⟨f, hfle, hxf⟩ := (hV i).exists_basicOpen_le (V := U ⊓ V i) ⟨x, ⟨hxU, hxi⟩⟩ hxi
    have hDU : X.basicOpen f ≤ U := hfle.trans inf_le_left
    refine ⟨X.basicOpen f, homOfLE hDU, ?_, hxf⟩
    obtain ⟨e, m', hm'⟩ := qcoh_exists_res_eq F (hV i) f (resF F hDU m)
    have hm'span : m' ∈ Submodule.span Γ(X, V i)
        (Set.range fun k => resF F (le_top : V i ≤ ⊤) (s k)) := by
      rw [hs i]; trivial
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hm'span
    obtain ⟨w, hw⟩ : IsUnit (resO (X.basicOpen_le f) f ^ e) :=
      (X.toRingedSpace.isUnit_res_basicOpen f).pow e
    let a : κ → Γ(X, X.basicOpen f) := fun k =>
      ((w⁻¹ : (Γ(X, X.basicOpen f))ˣ) : Γ(X, X.basicOpen f)) * resO (X.basicOpen_le f) (c k)
    have h₁ : resF F (X.basicOpen_le f) m' =
        ∑ k, resO (X.basicOpen_le f) (c k) • resF F (le_top : X.basicOpen f ≤ ⊤) (s k) := by
      rw [← hc, map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [resF_smul, resF_comp]
    have h₂ : ((w : Γ(X, X.basicOpen f))) • resF F hDU m =
        ∑ k, resO (X.basicOpen_le f) (c k) • resF F (le_top : X.basicOpen f ≤ ⊤) (s k) := by
      rw [← h₁, hm', hw]
    have key : resF F hDU m = ∑ k, a k • resF F (le_top : X.basicOpen f ≤ ⊤) (s k) := by
      have : resF F hDU m = ((w⁻¹ : (Γ(X, X.basicOpen f))ˣ) : Γ(X, X.basicOpen f)) •
          ((w : Γ(X, X.basicOpen f)) • resF F hDU m) := by
        rw [← mul_smul, Units.inv_mul, one_smul]
      rw [this, h₂, Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← mul_smul]
    have hsum : (π.val.app (op (X.basicOpen f)))
        (∑ k, (SheafOfModules.ιFree k).val.app (op (X.basicOpen f)) (a k)) =
          ∑ k, a k • resF F (le_top : X.basicOpen f ≤ ⊤) (s k) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [freeHomEquiv_symm_app_ιFree]
      rfl
    exact ⟨∑ k, (SheafOfModules.ιFree k).val.app (op (X.basicOpen f)) (a k), hsum.trans key.symm⟩
  have hπ : Epi π := ⟨fun g h hgh => (SheafOfModules.toSheaf X.ringCatSheaf).map_injective (by
    rw [← cancel_epi ((SheafOfModules.toSheaf X.ringCatSheaf).map π)]
    have := congrArg (SheafOfModules.toSheaf X.ringCatSheaf).map hgh
    exact ((SheafOfModules.toSheaf X.ringCatSheaf).map_comp π g).symm.trans
      (this.trans ((SheafOfModules.toSheaf X.ringCatSheaf).map_comp π h)))⟩
  exact ⟨{ I := κ, s := t, epi := hπ }, ⟨inferInstance⟩⟩
end GroundTheory.Arith.SchemeCoh
