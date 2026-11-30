-- Prove2me | solution 1 for GlobalTheory.ZH.PureWt.hasWt_iff_weight
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T07:06:12.832316+00:00
-- url     : https://prove2.me/submissions/c25b14bc-baa5-4c57-b423-c8901662e17c

import Mathlib
import Definitions.hex_57.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_HasWtZero
import Definitions.hex_d2.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsPartPartSec
import Definitions.hex_d3.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsPointTranslatePure
import Definitions.hex_9b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_CoordOfHasWeight
import Definitions.hex_b5.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_HasTorusWeightIffTorusEquivariant
import Theorems.hex_fc.hex_42.Thm_GlobalTheory_ZH_PureWt_cf_diag
import Theorems.hex_01.hex_ee.Thm_GlobalTheory_ZH_PureWt_exists_char_ne
import Theorems.hex_02.hex_b2.Thm_GlobalTheory_ZH_PureWt_translate_mem
import Theorems.hex_f6.hex_e0.Thm_GlobalTheory_ZH_PureWt_hasWt_mono
import Theorems.hex_e4.hex_01.Thm_GlobalTheory_ZH_PureWt_translate_appLE
import Theorems.hex_89.hex_2b.Thm_GlobalTheory_GtBaseChange_translate_mem
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_3d.hex_a3.Thm_GlobalTheory_ZH_WtPart_cf_ext
import Theorems.hex_79.hex_2d.Thm_GlobalTheory_splitTorusPointsEquiv_val
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_d8.hex_94.Thm_ReciprocityTheory_CA_ModDepthGE_mono
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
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
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.ZH
attribute [local instance] SplitExt.free SplitExt.finite
noncomputable section
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.PureWt
variable {S : Scheme.{0}} {E : SplitExt S} {G : Over S} [GrpObj G] (D : E.GtDatum G)
namespace GlobalTheory.ZH.PureWt
theorem _root_.solution : ∀ (k : Type) [Field k] [IsAlgClosed k] (E : SplitExt (Sp k)) (G : Over (Sp k)) [GrpObj G] (D : E.GtDatum G) (j : E.ChartIdx) (V : E.B.left.Opens) (hV : IsAffineOpen V) (h : V ≤ E.chart j) (f : Γ(G.left, D.q.left ⁻¹ᵁ V)) (α : E.X), UFib.HasWt D.i (D.q.left ⁻¹ᵁ V) f α ↔ ∀ χ, χ ≠ α → D.weight j V hV h χ f = 0 := by
  intro k _ _ E G _ D j V hV h f α
  have hb := D.coord j V hV h
  constructor
  · intro hf χ hχ
    obtain ⟨t, ht⟩ := exists_char_ne (k := k) E.basis hχ
    let c : k →+* Γ(Sp k, ⊤) := (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom
    let e := splitTorusPointsEquiv (Sp k) E.X G
    let τ := e.symm ((Units.map (G.hom.appTop.hom.comp c).toMonoidHom).comp t)
    have hτ : ∀ ψ, τ.left.appTop.hom (charUnit (Sp k) E.X ψ).val =
        G.hom.appTop.hom (c (t (Multiplicative.ofAdd ψ))) := fun ψ => by
      rw [← splitTorusPointsEquiv_val]
      change (e (e.symm _) _).val = _
      rw [e.apply_symm_apply]
      rfl
    have hle : D.q.left ⁻¹ᵁ V ≤ ((τ ≫ D.i) * 𝟙 G).left ⁻¹ᵁ (D.q.left ⁻¹ᵁ V) :=
      fun z hz => translate_mem D τ (𝟙 G) V z hz
    let κ : k →+* Γ(E.B.left, V) := (E.B.hom.appLE ⊤ V le_top).hom.comp c
    have e₁ := cf_diag hb (((τ ≫ D.i) * 𝟙 G).left.appLE _ _ hle).hom.toAddMonoidHom
      (fun ψ => κ (t (Multiplicative.ofAdd ψ)))
      (fun b ψ => translate_appLE D V τ hle _ ψ (hasWt_mono D j V h b ψ) _ (hτ ψ)) χ f
    have e₂ := cf_diag hb (AddMonoidHom.mulLeft ((D.q.left.app V).hom (κ (t (Multiplicative.ofAdd α)))))
      (fun _ => κ (t (Multiplicative.ofAdd α))) (fun _ _ => rfl) χ f
    have e₃ := e₁.symm.trans ((congrArg (WtPart.cf hb χ) (translate_appLE D V τ hle f α hf _ (hτ α))).trans e₂)
    rw [← sub_eq_zero, ← sub_mul, ← map_sub] at e₃
    exact ((IsUnit.mk0 _ (sub_ne_zero.2 fun e => ht (Units.ext e))).map κ).mul_right_eq_zero.1 e₃
  · intro hf
    have e : f = (D.q.left.app V).hom (WtPart.cf hb α f) * WtPart.mono D j V h (Multiplicative.ofAdd α) := by
      refine WtPart.cf_ext hb fun χ => ?_
      rw [WtPart.cf_mono]
      split_ifs with hχ
      · rw [hχ]
      · exact hf χ fun e => hχ e.symm
    rw [e]
    exact hasWt_mono D j V h _ α
end GlobalTheory.ZH.PureWt
