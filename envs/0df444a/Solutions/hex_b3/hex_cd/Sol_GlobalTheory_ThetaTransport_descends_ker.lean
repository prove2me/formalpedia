-- Prove2me | solution 1 for GlobalTheory.ThetaTransport.descends_ker
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T00:21:50.701646+00:00
-- url     : https://prove2.me/submissions/f51602ca-20bb-4382-ab72-ad9f3bce7a41

import Mathlib
import Definitions.hex_b2.hex_42.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeckePointLawsOfTransport
import Definitions.hex_d2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsThetaTraceMulTIff
import Definitions.hex_98.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSubgroupOfFinite
import Definitions.hex_cd.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsGenOfInvariant
import Definitions.hex_ce.hex_58.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsFiniteSurjectiveOfPoints
import Definitions.hex_23.hex_f1.Def_Formalism_LocalToGlobal_ProjectiveLattices_LocFrLoc
import Definitions.hex_6f.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIsRigIsoOfBaseChange
import Definitions.hex_d4.hex_36.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeckeIsogenyThetaGeneratorTransport
import Theorems.hex_20.hex_be.Thm_GlobalTheory_HeckeFrCompare_gx_ext
import Theorems.hex_cb.hex_85.Thm_GlobalTheory_HeckeFrCompare_push_res
import Theorems.hex_89.hex_d7.Thm_GlobalTheory_ThetaTrace_mem_transKer
import Theorems.hex_e2.hex_ea.Thm_GlobalTheory_ThetaTransport_descends_of_points
import Theorems.hex_bb.hex_d3.Thm_GlobalTheory_ThetaTransport_exists_toFib
import Theorems.hex_dc.hex_8e.Thm_GlobalTheory_ThetaTransport_toFib_comp
import Theorems.hex_83.hex_ee.Thm_GlobalTheory_ThetaTransport_toFib_taut
import Theorems.hex_a6.hex_8e.Thm_GlobalTheory_ThetaTransport_toFib_transl
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option autoImplicit false

section
noncomputable section
namespace GlobalTheory.HeckeFrCompare
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.IndefiniteRowSideFullHecke.FibrePushforwardExistenceTori
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable {Xo : Moduli Dw l}
section Swap
variable {Ω : Type} [CommRing Ω]
end Swap
end GlobalTheory.HeckeFrCompare
end
end
section
noncomputable section
namespace GlobalTheory.HeckeFrCompare
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.IndefiniteRowSideFullHecke.FibrePushforwardExistenceTori
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable {Xo : Moduli Dw l}
section Swap
variable {Ω : Type} [CommRing Ω]
end Swap
end GlobalTheory.HeckeFrCompare
end
end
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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR Formalism.L2.Pj
open GlobalTheory.IndefiniteRowSideFullHecke.FibrePushforwardExistenceTori GlobalTheory.HeckeFrCompare GlobalTheory.ThetaTrace
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.ThetaTransport
open GlobalTheory.CechPic GlobalTheory.HeckePoint GlobalTheory.HeckeCompare GlobalTheory.HeckePointLaw
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Geo.Tor.Level H}
  {Xo : Moduli Dw l}
variable {Ω : Type} [Field Ω] [IsAlgClosed Ω] {x x' : Sp Ω ⟶ Xo.X} {Ψ : Gx x ⟶ Gx x'} {p : ℕ}
theorem solution (h : IsLinHom Ψ) [Etale Ψ] [QuasiCompact Ψ] [Surjective Ψ] (U : (Gx x').Opens)
    (f : Γ(Gx x, Ψ ⁻¹ᵁ U)) (hf : ∀ (c : transKer Xo.univ.t.G Ψ)
      (e : Ψ ⁻¹ᵁ U ≤ (translT Xo.univ.t.G c.1).left ⁻¹ᵁ (Ψ ⁻¹ᵁ U)),
      ((translT Xo.univ.t.G c.1).left.appLE _ _ e).hom f = f) : ∃! g : Γ(Gx x', U), (Ψ.app U).hom g = f := by
  have := Xo.univ.t.semi.smooth
  have : Smooth (fst (Over.mk x') Xo.univ.t.G).left := by
    show Smooth (pullback.fst x' Xo.univ.t.G.hom)
    infer_instance
  refine descends_of_points (Ω := Ω) (fst (Over.mk x') Xo.univ.t.G).left Ψ
    (fun c : transKer Xo.univ.t.G Ψ => (translT Xo.univ.t.G c.1).left) (fun c => c.2) (fun y y' e e' => ?_) U f hf
  obtain ⟨σ, a, rfl⟩ := exists_toFib y
  obtain ⟨σ', a', rfl⟩ := exists_toFib y'
  have e₁ := congrArg (· ≫ (fst (Over.mk x') Xo.univ.t.G).left) e'
  simp only [Category.assoc] at e₁
  rw [h.1, toFib_fst] at e e₁
  rw [toFib_fst] at e₁
  subst e₁ e
  have e₂ : ptMap h _ a = ptMap h _ a' := Over.OverMorphism.ext (by
    rw [← toFib_comp, ← toFib_comp, reassoc_of% e'])
  let j : Over.mk x ⟶ (Over.mk (𝟙 _ ≫ x) : Over Xo.X) := Over.homMk (𝟙 _) (by simp)
  refine ⟨⟨j ≫ (a' * a⁻¹), ?_⟩, ?_⟩
  · have e₃ : ptMap h _ (toPt x (fst (Over.mk x) Xo.univ.t.G).left ≫ j ≫ (a' * a⁻¹)) = 1 := by
      have e₄ : toPt x (fst (Over.mk x) Xo.univ.t.G).left ≫ j = HeckeFrCompare.res x _ (Category.comp_id _) :=
        Over.OverMorphism.ext (Category.comp_id _)
      refine Over.OverMorphism.ext ?_
      rw [← Category.assoc, e₄, ← MonObj.comp_one (HeckeFrCompare.res x' _ (Category.comp_id _))]
      refine (push_res Ψ _ _ _).trans (congrArg (_ ≫ ·) ?_)
      show (ptMap h _ _).left = _
      rw [map_mul, map_inv, e₂, mul_inv_cancel]
    rw [mem_transKer, ← Category.id_comp (translT _ _).left, ← toFib_taut, toFib_transl]
    refine gx_ext (by rw [Category.assoc, h.1, toFib_fst]) ?_
    rw [Category.assoc, toFib_comp h, map_mul, e₃, _root_.one_mul, ← toFib_comp, toFib_taut, Category.id_comp]
  · have e₅ : toPt x (𝟙 _) ≫ j = 𝟙 _ := Over.OverMorphism.ext (Category.comp_id _)
    rw [toFib_transl, reassoc_of% e₅, inv_mul_cancel_right]
