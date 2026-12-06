-- Prove2me | solution 1 for GlobalTheory.ThetaTransport.quot_transl
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T05:31:10.623287+00:00
-- url     : https://prove2.me/submissions/12228858-465c-496b-b605-2ce2ee2a8d96

import Mathlib
import Definitions.hex_b2.hex_42.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeckePointLawsOfTransport
import Definitions.hex_d2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsThetaTraceMulTIff
import Definitions.hex_98.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSubgroupOfFinite
import Definitions.hex_cd.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsGenOfInvariant
import Definitions.hex_ce.hex_58.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsFiniteSurjectiveOfPoints
import Definitions.hex_23.hex_f1.Def_Formalism_LocalToGlobal_ProjectiveLattices_LocFrLoc
import Definitions.hex_6f.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIsRigIsoOfBaseChange
import Definitions.hex_d4.hex_36.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeckeIsogenyThetaGeneratorTransport
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Theorems.hex_c3.hex_61.Thm_GlobalTheory_HeckeFrCompare_toFib_res
import Theorems.hex_89.hex_d7.Thm_GlobalTheory_ThetaTrace_mem_transKer
import Theorems.hex_0c.hex_be.Thm_GlobalTheory_ThetaTransport_exists_const
import Theorems.hex_62.hex_1b.Thm_GlobalTheory_ThetaTransport_exists_primGen
import Theorems.hex_96.hex_47.Thm_GlobalTheory_ThetaTransport_exists_quotGen
import Theorems.hex_bb.hex_d3.Thm_GlobalTheory_ThetaTransport_exists_toFib
import Theorems.hex_69.hex_8f.Thm_GlobalTheory_ThetaTransport_exists_transl_const
import Theorems.hex_bf.hex_59.Thm_GlobalTheory_ThetaTransport_prod_prim
import Theorems.hex_d7.hex_e8.Thm_GlobalTheory_ThetaTransport_ptMap_act
import Theorems.hex_8c.hex_0b.Thm_GlobalTheory_ThetaTransport_res_taut
import Theorems.hex_58.hex_1f.Thm_GlobalTheory_ThetaTransport_surj_gx
import Theorems.hex_dc.hex_8e.Thm_GlobalTheory_ThetaTransport_toFib_comp
import Theorems.hex_83.hex_ee.Thm_GlobalTheory_ThetaTransport_toFib_taut
import Theorems.hex_a6.hex_8e.Thm_GlobalTheory_ThetaTransport_toFib_transl
import Theorems.hex_2c.hex_ca.Thm_P2M_ReciprocityTheory_ChartRestriction_G_DVR_prod_sum__19c72914c5cb
import Theorems.hex_ac.hex_9c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_invGen_isGen
import Theorems.hex_e6.hex_80.Thm_ReciprocityTheory_ChartRestriction_G_DVR_mulGen_isGen
import Theorems.hex_5c.hex_4f.Thm_ReciprocityTheory_ChartRestriction_G_DVR_prod_neg
import Theorems.hex_b1.hex_e6.Thm_ReciprocityTheory_ChartRestriction_G_DVR_pullGen_isGen
import Theorems.hex_1e.hex_5c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_inv
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull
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
variable {Ω : Type} [CommRing Ω] {x x' : Sp Ω ⟶ Xo.X} {Ψ : Gx x ⟶ Gx x'} {Z : Scheme.{0}}
variable {x₁ x₂ : Sp Ω ⟶ Xo.X} {Ψ₁ : Gx x ⟶ Gx x₁} {Ψ₂ : Gx x ⟶ Gx x₂} {k : ℤ}
  {β₁ : LB.Gen (isoLB Xo.univ.t.G Xo.univ.t.PP Ψ₁ k)} {β₂ : LB.Gen (isoLB Xo.univ.t.G Xo.univ.t.PP Ψ₂ k)}
theorem solution (l₁ : IsLinHom Ψ₁) (l₂ : IsLinHom Ψ₂) (h₁ : β₁.IsGen) (h₂ : β₂.IsGen)
    {c : Over.mk x ⟶ Xo.univ.t.G} (c₁ : c ∈ transKer _ Ψ₁) (c₂ : c ∈ transKer _ Ψ₂)
    (d₁ : c ≫ Xo.univ.t.act.act H.w0 ∈ transKer _ Ψ₁) (d₂ : c ≫ Xo.univ.t.act.act H.w0 ∈ transKer _ Ψ₂)
    (r : Z ⟶ Gx x) (z : Z) {J} (hJ : Good Xo.univ.t.PP.L z J) :
    val β₁ (r ≫ (translT Xo.univ.t.G c).left) z J * (val β₂ (r ≫ (translT Xo.univ.t.G c).left) z J)⁻¹ =
      val β₁ r z J * (val β₂ r z J)⁻¹ := by
  obtain ⟨g, hg, hv⟩ := exists_quotGen h₁ h₂
  obtain ⟨π, hπ⟩ := exists_primGen Xo.univ.t
  rw [← hv _ _ z J hJ, ← hv _ _ z J hJ]
  obtain ⟨σ, y, rfl⟩ := exists_toFib r
  have := Xo.univ.t.act.hom H.w0
  let w := Xo.univ.t.act.act H.w0
  let t₀ := (fst (Over.mk x) Xo.univ.t.G).left
  have F : ∀ (a : Over.mk (t₀ ≫ x) ⟶ Xo.univ.t.G) (V : Type) [CommGroup V] (h : (Gx x ⟶ Xo.univ.t.G.left) → V),
      ∏ i, h (toFib x t₀ a ≫ (![Ψ₂ ≫ (snd (Over.mk x₂) Xo.univ.t.G).left,
        Ψ₁ ≫ (snd (Over.mk x₁) Xo.univ.t.G).left] : Fin 2 → _) i) ^ (![1, -1] : Fin 2 → ℤ) i =
        h (ptMap l₂ t₀ a).left * (h (ptMap l₁ t₀ a).left)⁻¹ := fun a V _ h => by
    rw [Fin.prod_univ_two, ← zpow_neg_one, ← zpow_one (h (ptMap l₂ t₀ a).left)]; rfl
  let P := fun a : Over.mk (t₀ ≫ x) ⟶ Xo.univ.t.G => LB.pullGen _ _ _ g (toFib x t₀ a)
  have gP : ∀ a, (P a).IsGen := fun a => pullGen_isGen _ _ _ _ hg _
  obtain ⟨κ, hκ⟩ := exists_const Xo.univ.t.PP.isLB t₀ (surj_gx x) (fun V _ h => by
      refine (prod_sum₂ (K := (Fin 2 ⊕ Fin 2) ⊕ Fin 4) (K' := ((Fin 2 ⊕ Fin 2) ⊕ Fin 2) ⊕ Fin 4) (U := V) _
        (prod_sum₂ (K := Fin 2 ⊕ Fin 2) (K' := Fin 4) (U := V) _
          (prod_sum₂ (K := Fin 2) (K' := Fin 2) (U := V) _ (F _ V h) (F _ V h)) (prod_prim _ (ptMap l₁ t₀ (taut x)) h))
        (prod_neg _ _ (prod_sum₂ (K := (Fin 2 ⊕ Fin 2) ⊕ Fin 2) (K' := Fin 4) (U := V) _
          (prod_sum₂ (K := Fin 2 ⊕ Fin 2) (K' := Fin 2) (U := V) _
            (prod_sum₂ (K := Fin 2) (K' := Fin 2) (U := V) _ (F _ V h) (F _ V h)) (F _ V h))
          (prod_prim _ (ptMap l₂ t₀ (taut x)) h)))).trans ?_
      rw [map_mul, map_mul, map_one, map_one, ptMap_act, ptMap_act]
      apply Additive.ofMul.injective
      simp only [ofMul_mul, ofMul_inv, ofMul_pow, ofMul_one]
      abel)
    (mulGen_isGen _ _ _ _ _ _ _ (mulGen_isGen _ _ _ _ _ _ _ (mulGen_isGen _ _ _ _ _ _ _
        (gP (taut x * taut x ≫ w)) (gP 1)) (pullGen_isGen _ _ _ _ hπ (ptMap l₁ t₀ (taut x)).left))
      (invGen_isGen _ _ _ _ (mulGen_isGen _ _ _ _ _ _ _ (mulGen_isGen _ _ _ _ _ _ _ (mulGen_isGen _ _ _ _ _ _ _
        (gP (taut x)) (gP (taut x))) (gP (taut x ≫ w))) (pullGen_isGen _ _ _ _ hπ (ptMap l₂ t₀ (taut x)).left))))
  let v := fun a : Over.mk (σ ≫ x) ⟶ Xo.univ.t.G => val g (toFib x σ a) z J
  have vP : ∀ a b, val (P b) (toFib x σ a) z J = v (HeckeFrCompare.res x (toFib x σ a) (toFib_fst x σ a) ≫ b) :=
    fun a b => (val_pull hJ _ _ _).trans (by rw [← toFib_res x _ (toFib_fst x σ a)])
  have tm : ∀ {x' : Sp Ω ⟶ Xo.X} {Ψ : Gx x ⟶ Gx x'} (l : IsLinHom Ψ) a,
      toFib x σ a ≫ (ptMap l t₀ (taut x)).left = toFib x σ a ≫ Ψ ≫ (snd (Over.mk x') Xo.univ.t.G).left :=
    fun l a => by rw [← toFib_comp, toFib_taut, Category.id_comp]
  have E₁ : ∀ a, (v (a * a ≫ w) * v 1 * val π (toFib x σ a ≫ Ψ₁ ≫ (snd (Over.mk x₁) Xo.univ.t.G).left) z J *
      (v a * v a * v (a ≫ w) * val π (toFib x σ a ≫ Ψ₂ ≫ (snd (Over.mk x₂) Xo.univ.t.G).left) z J)⁻¹).val =
      gs σ z ⊤ κ := fun a => by
    have := hκ _ (toFib x σ a) z J hJ
    rw [toFib_fst, val_mul hJ, val_inv, val_mul hJ, val_mul hJ, val_mul hJ, val_mul hJ, val_mul hJ, vP, vP, vP, vP,
      val_pull hJ, val_pull hJ, tm, tm, MonObj.comp_mul, MonObj.comp_one, ← Category.assoc, res_taut] at this
    exact this
  have E₂ : ∀ c' : Over.mk x ⟶ Xo.univ.t.G, c' ∈ transKer _ Ψ₁ → c' ∈ transKer _ Ψ₂ →
      ∃ u, ∀ a, v (toPt x σ ≫ c' * a) = u * v a := fun c' a₁ a₂ => by
    obtain ⟨b, hb⟩ := exists_transl_const hg (c := c') fun i => by
      fin_cases i
      · exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) a₂)
      · exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) a₁)
    have hb' : ∀ a, (v (toPt x σ ≫ c' * a) * (v a)⁻¹).val = gs σ z ⊤ b := fun a => by
      have := hb _ (toFib x σ a) z J hJ
      rwa [toFib_fst, toFib_transl] at this
    exact ⟨_, fun a => mul_inv_eq_iff_eq_mul.1 (Units.ext ((hb' a).trans (hb' 1).symm))⟩
  obtain ⟨u, hu⟩ := E₂ c c₁ c₂
  obtain ⟨u', hu'⟩ := E₂ _ d₁ d₂
  have E₃ := Units.ext ((E₁ (toPt x σ ≫ c * y)).trans (E₁ y).symm)
  rw [MonObj.mul_comp, Category.assoc, _root_.mul_mul_mul_comm, _root_.mul_assoc (toPt x σ ≫ c), hu, hu', hu, hu',
    ← toFib_transl, Category.assoc, Category.assoc, reassoc_of% (mem_transKer.1 c₁),
    reassoc_of% (mem_transKer.1 c₂)] at E₃
  have : u = 1 := by
    apply Additive.ofMul.injective
    have E₄ := congrArg Additive.ofMul E₃
    simp only [ofMul_mul, ofMul_inv, ofMul_one] at E₄ ⊢
    linear_combination (norm := abel) -E₄
  rw [toFib_transl]
  exact (hu y).trans (by rw [this, _root_.one_mul])
