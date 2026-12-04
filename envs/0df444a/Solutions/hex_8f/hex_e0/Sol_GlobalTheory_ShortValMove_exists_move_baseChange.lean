-- Prove2me | solution 1 for GlobalTheory.ShortValMove.exists_move_baseChange
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T22:48:50.119999+00:00
-- url     : https://prove2.me/submissions/687faa7c-4e4c-45c5-a770-197bad34b3ef

import Mathlib
import Definitions.hex_18.hex_dd.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThShort
import Definitions.hex_80.hex_d5.Def_Formalism_LocalToGlobal_ProjectiveLattices_IsLevMove
import Definitions.hex_10.hex_ad.Def_Formalism_LocalToGlobal_ProjectiveLattices_AllTest
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_a9.hex_40.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_CIndBC
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_e9.hex_55.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsFramedPointBaseChangeAlgHom
import Definitions.hex_27.hex_93.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FramedPointBaseChangeLaws
import Definitions.hex_96.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsIsUUOver
import Definitions.hex_bd.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_HarmonicValuesInvariantUniversalEndomorphismStatement
import Definitions.hex_b2.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ShortThetaValueUnderLevelMove
import Theorems.hex_c0.hex_21.Thm_GlobalTheory_ShortValMove_secRel_of_charts
import Theorems.hex_24.hex_4c.Thm_GlobalTheory_ShortValMove_sv_pull
import Theorems.hex_6e.hex_35.Thm_GlobalTheory_FramedBaseChange_pulledGroup_hom_ext
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.ShortValMove
open GlobalTheory.TranslMove GlobalTheory.VVRank
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Geo.Tor.Level H}
  {Xo : Moduli Dw l} {c : Coeff l}
namespace GlobalTheory.ShortValMove
theorem _root_.solution {S T : Type} [CommRing S] [Algebra c.F S] [CommRing T] [Algebra c.F T]
    {ρ : Xo.X ⟶ Xo.X} {ν : SABMap Xo.univ.t Xo.univ.t ρ} {y y' : FrPt Xo c S} (hm : FrMove ρ ν y y')
    {φ : S →ₐ[c.F] T} {z z' : FrPt Xo c T} (h : FrMap φ y z) (h' : FrMap φ y' z') :
    z'.x = z.x ≫ ρ ∧ (∀ τ i, z'.u τ i = z.u τ i ≫ ν.φ) ∧
    ∃ (pm : Gx z.x ⟶ Gx z'.x) (w : LB.Iso Xo.univ.t.PP.L (Xo.univ.t.PP.L.pull ν.cm.F)),
      pm ≫ (fst (Over.mk z'.x) Xo.univ.t.G).left = (fst (Over.mk z.x) Xo.univ.t.G).left ∧
      pm ≫ (snd (Over.mk z'.x) Xo.univ.t.G).left = (snd (Over.mk z.x) Xo.univ.t.G).left ≫ ν.φ ∧
      CubIso ν w ∧ SecRel (T := Over.mk z.x) (T₀ := Over.mk z'.x) w pm z'.s z.s := by
  obtain ⟨hx, hu, pm, w, hf, hs, hw, hc⟩ := hm
  obtain ⟨gx, gu, p, ps, pf, pa⟩ := h
  obtain ⟨gx', gu', p', ps', pf', pa'⟩ := h'
  have hL := Xo.univ.t.PP.isLB
  have ex : z'.x = z.x ≫ ρ := by rw [gx', gx, hx, Category.assoc]
  have sq : (fst (Over.mk z.x) Xo.univ.t.G).left ≫ z'.x =
      ((snd (Over.mk z.x) Xo.univ.t.G).left ≫ ν.φ) ≫ Xo.univ.t.G.hom := by
    rw [Category.assoc, ν.cart.1.w, ex, ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ ρ) ((Over.w (fst (Over.mk z.x) Xo.univ.t.G)).trans
      (Over.w (snd (Over.mk z.x) Xo.univ.t.G)).symm)
  let q : Gx z.x ⟶ Gx z'.x := pullback.lift (f := z'.x) (g := Xo.univ.t.G.hom) _ _ sq
  have qf : q ≫ (fst (Over.mk z'.x) Xo.univ.t.G).left = (fst (Over.mk z.x) Xo.univ.t.G).left :=
    pullback.lift_fst _ _ _
  have qs : q ≫ (snd (Over.mk z'.x) Xo.univ.t.G).left = (snd (Over.mk z.x) Xo.univ.t.G).left ≫ ν.φ :=
    pullback.lift_snd _ _ _
  have comm : q ≫ p' = p ≫ pm := FramedBaseChange.pulledGroup_hom_ext _ _
    (by rw [Category.assoc, ps', qs, Category.assoc, hs, ← Category.assoc, ps])
    (by rw [Category.assoc, pf', ← Category.assoc, qf, Category.assoc, hf, pf])
  have R := secRel_of_charts (T := Over.mk y.x) (T₀ := Over.mk y'.x) hL hL hs y'.s y.s hc
  refine ⟨ex, fun τ i => by rw [gu', gu, hu, Category.assoc], q, w, qf, qs, hw, fun Z r t J₀ J hJ₀ hJ => ?_⟩
  have a₁ := sv_pull p' ps' pa' (r ≫ q) t hJ₀
  have a₂ := sv_pull p ps pa r t hJ
  have a₃ := R Z (r ≫ p) t J₀ J hJ₀ hJ
  rw [Category.assoc, comm, ← Category.assoc] at a₁
  rw [Category.assoc r p (snd (Over.mk y.x) Xo.univ.t.G).left, ps] at a₃
  exact a₁.symm.trans (a₃.trans (congrArg _ a₂))
end GlobalTheory.ShortValMove
