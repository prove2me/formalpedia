-- Prove2me | solution 1 for Formalism.MainNotions.PDVS.thetaCuspidalChain_of_aux1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T16:34:27.818876+00:00
-- url     : https://prove2.me/submissions/5a36a7d3-202a-4e76-b20c-2391a32778a9

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5f.hex_77.Def_Formalism_LocalRingCardinality_DataTheta
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_d3.hex_01.Def_Formalism_SharpRestriction_Divisibility_ZetaProductPairs
import Definitions.hex_b0.hex_61.Def_Formalism_SharpRestriction_LevelLetterCocycles_TwGood
import Definitions.hex_80.hex_99.Def_Formalism_SharpRestriction_Divisibility_FunctionModelRallisFromInputs
import Theorems.hex_8e.hex_1c.Thm_Formalism_MainNotions_PDVS_isMu_muOf
import Theorems.hex_65.hex_fb.Thm_Formalism_MainNotions_PDVS_towerHyp_of_weightHyp
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.PDVS
open Formalism.BasicNotions MeasureTheory
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace Formalism.MainNotions.PDVS
theorem _root_.solution (T : ThetaX D) (h : Conclusion1 D T) : Formalism.MainNotions.ZetaProductPairs.ThetaCuspidalChain T := by
  intro hW
  have hH := towerHyp_of_weightHyp T hW
  have key : ∀ μ : D.what₂.Tup, ThetaDescentTowerConditions T (Formalism.MainNotions.ZetaProductPairs.parD T) (muOf T μ) :=
    fun μ => h _ hH _ (isMu_muOf T μ)
  have c1 : ∀ (μ : D.what₂.Tup) (j : ℕ), j < D.R.m → ∀ (W V : TH.HSp D), T.Ys D.R.t (j + 1) = W →
      T.Ys D.R.t j = V → ∀ (Φ : T.Sch W V) (F : T.cusp W),
      T.conjAF W (F : T.AF W) ∈ T.typ W ((Formalism.MainNotions.ZetaProductPairs.parD T).Dpar (j + 1)) →
      T.th W V (T.carY μ (j + 1) (j + 1)) (T.carY μ (j + 1) j) Φ F ∈ T.cusp V →
      T.conjAF V (T.th W V (T.carY μ (j + 1) (j + 1)) (T.carY μ (j + 1) j) Φ F) ∈
        T.typ V ((Formalism.MainNotions.ZetaProductPairs.parD T).Dpar j) := by
    rintro μ j hj W V rfl rfl Φ F hF hc
    exact (key μ).1 j hj Φ F hF hc
  have c2 : ∀ (μ : D.what₂.Tup) (j : ℕ), j < D.R.m → ∀ i, 1 ≤ i → i ≤ (sigYD D.R j).2 →
      ∀ (W : TH.HSp D), T.Ys D.R.t (j + 1) = W → ∀ (Φ : T.Sch W (T.YsLow D.R.t j i)) (F : T.cusp W),
      T.conjAF W (F : T.AF W) ∈ T.typ W ((Formalism.MainNotions.ZetaProductPairs.parD T).Dpar (j + 1)) →
      T.th W _ (T.carY μ (j + 1) (j + 1)) (T.carY μ (j + 1) j) Φ F = 0 := by
    rintro μ j hj i hi1 hi2 W rfl Φ F hF
    exact (key μ).2 j hj i hi1 hi2 Φ F hF
  refine And.intro ?_ ?_
  · intro μ j hj Φ F hF hcu
    have hty : ∀ (k : ℕ) (x : T.AF (D.sp.Y k)), Formalism.MainNotions.ZetaProductPairs.InChain T μ k x →
        x ∈ T.cusp (D.sp.Y k) → Formalism.MainNotions.ZetaProductPairs.IsTypeDv T k x := by
      intro k x hx
      induction hx with
      | top x0 h0 => exact fun _ => h0
      | step j' hj' Φ' F' _ ih =>
        exact fun hc' => c1 μ j' hj' _ _ (T.Ys_rec (j' + 1) (by omega)) (T.Ys_rec j' hj'.le) Φ' F'
          (ih F'.2) hc'
    exact c1 μ j hj _ _ (T.Ys_rec (j + 1) (by omega)) (T.Ys_rec j hj.le) Φ F (hty (j + 1) _ hF F.2) hcu
  · intro μ j hj i hi1 hi2 Φ F hF
    exact c2 μ j hj i hi1 hi2 _ (T.Ys_rec (j + 1) (by omega)) Φ F hF
end Formalism.MainNotions.PDVS
