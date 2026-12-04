-- Prove2me | solution 1 for GlobalTheory.ArcPts.Transfer.exists_down
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T23:20:13.942604+00:00
-- url     : https://prove2.me/submissions/24241aa8-8998-4625-b125-6abecad7aa7b

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_5d.hex_4a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ToStkAInjective
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_00.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFShiftZeroIff
import Definitions.hex_24.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_GermEqZeroOfThickenings
import Definitions.hex_e3.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_LinearIndependentOfIsExtension
import Definitions.hex_98.hex_23.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsSecThroughUp
import Theorems.hex_c2.hex_39.Thm_GlobalTheory_ArcPts_Transfer_exists_secThrough_up
import Theorems.hex_ff.hex_7f.Thm_GlobalTheory_ArcPts_Transfer_zero_down
import Theorems.hex_69.hex_4e.Thm_GlobalTheory_ArcPts_Transfer_exists_frm_down
import Theorems.hex_d1.hex_b7.Thm_GlobalTheory_ArcPts_Transfer_fibIso_fst
import Theorems.hex_7c.hex_ad.Thm_GlobalTheory_ArcPts_Transfer_left_zero
import Theorems.hex_f4.hex_11.Thm_GlobalTheory_ArcPts_Transfer_hasVal_fib_iff
import Theorems.hex_a8.hex_e7.Thm_GlobalTheory_ArcPts_Transfer_rig_fib_iff
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_aa.hex_01.Thm_GlobalTheory_FunDescent_hom_ext
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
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
noncomputable section
open GlobalTheory GlobalTheory.ArcPts GlobalTheory.ArcPts.Transfer
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArcPts GlobalTheory.ConstFam GlobalTheory.FormalValue
open scoped CategoryTheory.Obj LaurentSeries PowerSeries
open MonObj
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} [StarRing (𝓞 E)] {S S' : Scheme.{0}}
  {A : AnArc (𝓞 E)} {t : SAB H S} {t' : SAB H S'} {f : S' ⟶ S} {m : SABMap t' t f}
  {w : LB.Iso t'.PP.L (t.PP.L.pull m.φ)} {y' : Sp ℂ⸨X⸩ ⟶ S'}
namespace GlobalTheory.ArcPts.Transfer
theorem _root_.solution (hw : IsRigIso m.cm t'.PP t.PP w) (Φ : GenPts A t (y' ≫ f)) :
    ∃ Φ' : GenPts A t' y', GenPts.Rel m w Φ' Φ := by
  have hψ : ∀ _ : Fin 1, pullback.fst t'.G.hom y' ≫ m.φ = (fibIso m y').hom ≫ pullback.fst t.G.hom (y' ≫ f) :=
    fun _ => fibIso_fst m y'
  let x : A.V → (Over.mk y' ⟶ t'.G) := fun v =>
    Over.homMk (m.cart.1.lift (Φ.x v).left y' (Over.w (Φ.x v))) (m.cart.1.lift_snd _ _ _)
  have hx : ∀ v, (x v).left ≫ m.φ = (Φ.x v).left := fun v => m.cart.1.lift_fst _ _ _
  have ext : ∀ a b : Over.mk y' ⟶ t'.G, a.left ≫ m.φ = b.left ≫ m.φ → a = b := fun a b h =>
    Over.OverMorphism.ext (m.cart.1.hom_ext h ((Over.w a).trans (Over.w b).symm))
  have add : ∀ v v', x (v + v') = x v * x v' := fun v v' => ext _ _ (by
    rw [hx, Φ.add]
    exact m.cart.2 (Over.mk y') (x v) (x v') (Φ.x v) (Φ.x v') (hx v).symm (hx v').symm)
  choose τ hτ hr using fun v => exists_frm_down (w := w) (x := (x v).left) (τ := Φ.τ v) hw.1 t.PP.isLB t'.PP.isLB
    (by have := Φ.frm v; rw [← hx v] at this; exact this)
  choose sig hsig using fun j α th => exists_secThrough hw.1 t.PP.isLB t'.PP.isLB hψ (Φ.sig j α th)
  refine ⟨⟨x, add, fun e v => ext _ _ ?_, τ, hτ, ?_, sig, fun j _ α th hth v => ?_, fun j _ s => ?_,
    fun j _ s hs i => ?_⟩, rfl, fun v => ⟨hx v, hr v⟩⟩
  · rw [hx, Φ.lin, Over.comp_left, Over.comp_left, ← hx, Category.assoc, Category.assoc, m.act]
  · exact (rig_fib_iff m y' hw (hx 0) (left_zero x add) (hr 0)).2 Φ.rig
  · exact (hasVal_fib_iff m y' (hsig j α th) (hx v) (hr v) _).2 (Φ.val j α th hth v)
  · obtain ⟨a, ha⟩ := exists_secThrough_up hw.1 t.PP.isLB t'.PP.isLB hψ s
    obtain ⟨g, hg, hv⟩ := Φ.span j a
    exact ⟨g, hg, fun v => (hasVal_fib_iff m y' ha (hx v) (hr v) _).2 (hv v)⟩
  · obtain ⟨a, ha⟩ := exists_secThrough_up hw.1 t.PP.isLB t'.PP.isLB hψ s
    exact zero_down t.PP.isLB ha
      (Φ.sep j a fun v => (hasVal_fib_iff m y' ha (hx v) (hr v) _).1 (hs v)) i
end GlobalTheory.ArcPts.Transfer
