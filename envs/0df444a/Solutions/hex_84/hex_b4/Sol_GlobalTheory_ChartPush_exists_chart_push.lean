-- Prove2me | solution 1 for GlobalTheory.ChartPush.exists_chart_push
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T11:51:05.742732+00:00
-- url     : https://prove2.me/submissions/cb3598a2-929b-456f-822e-120bc710af7b

import Mathlib
import Definitions.hex_18.hex_dd.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThShort
import Definitions.hex_80.hex_d5.Def_Formalism_LocalToGlobal_ProjectiveLattices_IsLevMove
import Definitions.hex_10.hex_ad.Def_Formalism_LocalToGlobal_ProjectiveLattices_AllTest
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_a9.hex_40.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_CIndBC
import Definitions.hex_cb.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsAdjointnessSeriesOfFrames
import Definitions.hex_08.hex_55.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GermDPf
import Definitions.hex_77.hex_6c.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_CIndBCNab
import Definitions.hex_05.hex_68.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_PrimUniqPf
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_58.hex_10.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_VtUniq
import Definitions.hex_42.hex_07.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_NonemptyCubicalPull
import Definitions.hex_be.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsNatCastSmulCoeffIsIntegral
import Definitions.hex_e7.hex_84.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_HarmonicValuesInvariantUniversalEndomorphism
import Theorems.hex_d3.hex_27.Thm_GlobalTheory_ChartPush_isChart_push
import Theorems.hex_4c.hex_59.Thm_GlobalTheory_ChartPush_exists_frRel
import Theorems.hex_ad.hex_77.Thm_GlobalTheory_ChartPush_isFrame_push
import Theorems.hex_30.hex_c2.Thm_GlobalTheory_ChartPush_rig_push
import Theorems.hex_5a.hex_4b.Thm_GlobalTheory_ChartPush_isGerm_push
import Theorems.hex_09.hex_d4.Thm_GlobalTheory_ChartPush_const_ad
import Theorems.hex_0e.hex_7e.Thm_Formalism_L2_Pj_isChart_iff
import Theorems.hex_95.hex_7d.Thm_Formalism_L2_Pj_isFrame_iff
import Theorems.hex_c4.hex_bc.Thm_Formalism_L2_Pj_isGerm_iff
import Theorems.hex_3e.hex_ed.Thm_Formalism_L2_Pj_isPrim_iff
import Theorems.hex_4b.hex_8e.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_isAbelianScheme_univ
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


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
open GlobalTheory GlobalTheory.ChartPush
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {X X' : Scheme.{0}} {t : SAB H X}
  {t' : SAB H X'} {ρ : X' ⟶ X} (ν : SABMap t' t ρ)
variable {ν} {w : LB.Iso t'.PP.L (t.PP.L.pull ν.cm.F)}
variable {Dw : Datum H} {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} [StarRing (𝓞 E)]
  {S : Type} [CommRing S] [Algebra c.F S] [Algebra ℚ S]
set_option maxHeartbeats 400000
namespace GlobalTheory.ChartPush
theorem _root_.solution (hG : GlobalFnsSt) {ρ : Xo.X ⟶ Xo.X} (ν : SABMap Xo.univ.t Xo.univ.t ρ) {y y' : FrPt Xo c S}
    {pm : Gx y.x ⟶ Gx y'.x} {w : LB.Iso Xo.univ.t.PP.L (Xo.univ.t.PP.L.pull ν.cm.F)} (h0 : y'.x = y.x ≫ ρ)
    (p₁ : pm ≫ (fst (Over.mk y'.x) Xo.univ.t.G).left = (fst (Over.mk y.x) Xo.univ.t.G).left)
    (p₂ : pm ≫ (snd (Over.mk y'.x) Xo.univ.t.G).left = (snd (Over.mk y.x) Xo.univ.t.G).left ≫ ν.φ)
    (hw : CubIso ν w) (hu : ∀ τ i, y'.u τ i = y.u τ i ≫ ν.φ) (C : ChartAt Xo c y) :
    ∃ (x : ∀ m, jO y' C.d m 1 ⟶ Xo.univ.t.G) (e : ∀ m, FrTy y' C.d x m),
      IsChart y' C.d C.B.G.F C.B.A.act C.uvec x ∧
      IsFrame y' C.d x C.B.G.F C.B.A.act C.B.ph1 C.B.ph2 C.B.sy C.B.ad e ∧
      LB.Gen.Corr Xo.univ.t.PP.L _ _ _ _
        (LB.pullGen Xo.univ.t.PP.L _ _ (eL y' C.d x C.B.A.act e C.wP 0)
          (homAt y'.x (jetAug : Jet S (Fin 1 × Fin C.d) 0 →ₐ[S] S)).left)
        (rigT Xo.univ.t.G Xo.univ.t.PP.L Xo.univ.t.PP.rig (overAt y'.x S) 1) ∧
      ∀ (k : ℕ) (s : LB.Sec (LPow Xo.univ.t.G Xo.univ.t.PP.L k (ptO Xo y.x)))
        (s' : LB.Sec (LPow Xo.univ.t.G Xo.univ.t.PP.L k (ptO Xo y'.x))),
        (∀ (Z : Scheme.{0}) (r : Z ⟶ Gx y.x) (z : Z) J J', Good Xo.univ.t.PP.L z J → Good Xo.univ.t.PP.L z J' →
          sv Xo.univ.t s' (r ≫ pm) z J =
            (om w z J J' (r ≫ (snd (Over.mk y.x) Xo.univ.t.G).left) ^ k).val * sv Xo.univ.t s r z J') →
        ∀ f, IsGerm y C.d C.x C.B.A.act C.e C.wP k s f → IsGerm y' C.d x C.B.A.act e C.wP k s' f := by
  have hA := isAbelianScheme_univ Xo
  have hc := (isChart_iff y C.d C.B.G.F C.B.A.act C.uvec C.x).1 C.chart
  have hf := (isFrame_iff y C.d C.x _ _ _ _ _ _ C.e).1 C.frame
  have hP := (isPrim_iff C.wP).1 C.prim
  have hc₁ := isChart_push (ν := ν) h0.symm hc
  have hx : ∀ m, (C.x m).left ≫ ν.φ = (pu ν h0.symm _ (C.x m)).left := fun _ => rfl
  obtain ⟨e, hg, he⟩ := exists_frRel (x := fun m => pu ν h0.symm _ (C.x m)) hw.1 hx C.e hf.gen
  have g₁ := isFrame_push hG hA hw.1 hw.2.2 hc hx he hg (const_ad C.B) hf
  have r₀ : LB.Gen.Corr Xo.univ.t.PP.L _ _ _ _ (LB.pullGen Xo.univ.t.PP.L _ _
      (eLG Xo.univ.t y.x C.d C.x C.B.A.act C.e C.wP 0) (homAt y.x (jetAug : Jet S (Fin 1 × Fin C.d) 0 →ₐ[S] S)).left)
      (rigT Xo.univ.t.G Xo.univ.t.PP.L Xo.univ.t.PP.rig (overAt y.x S) 1) := C.rig0
  have g₂ := rig_push hG hA hw.1 h0.symm hw.2.1 hP hP hc hx he r₀
  have e₁ : (fun ℓ : Lt1 Dw => y'.u ℓ.1 ℓ.2) = fun ℓ => y.u ℓ.1 ℓ.2 ≫ ν.φ := funext fun ℓ => hu _ _
  refine ⟨fun m => pu ν h0.symm _ (C.x m), e, ?_, ?_, ?_, fun k s s' hs f hf => ?_⟩
  · refine (isChart_iff y' C.d _ _ _ _).2 ?_
    rw [e₁]
    exact hc₁
  · exact (isFrame_iff y' C.d _ _ _ _ _ _ _ e).2 g₁
  · exact g₂
  · have hf' := (isGerm_iff y C.d _ _ _ _ k s f).1 hf
    have g₃ := isGerm_push hG hA hw.1 hw.2.1 hP hP hc hc₁ hx he hg p₁ p₂ hs hf'
    exact (isGerm_iff y' C.d _ _ e _ k s' f).2 g₃
end GlobalTheory.ChartPush
