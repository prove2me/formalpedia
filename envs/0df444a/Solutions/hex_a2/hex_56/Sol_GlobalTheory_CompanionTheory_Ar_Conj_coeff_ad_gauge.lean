-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Conj.coeff_ad_gauge
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T09:49:43.579464+00:00
-- url     : https://prove2.me/submissions/54ddd9db-5907-48f5-9f8c-616f314b3cd3

import Mathlib
import Definitions.hex_7e.hex_bb.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_BetaInt
import Definitions.hex_c8.hex_ad.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_HStable
import Definitions.hex_77.hex_ea.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_CoeffSyGauge
import Theorems.hex_d7.hex_65.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_coeff_ad_side1
import Theorems.hex_e8.hex_d6.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_coeff_ad_side2
import Theorems.hex_3c.hex_bf.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_coeff_ev_low
import Theorems.hex_87.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_coeff_expS_two
import Theorems.hex_4f.hex_2d.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_const_actK
import Theorems.hex_1b.hex_d8.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_degree_xz
import Theorems.hex_cf.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_eval_first_point_rename
import Theorems.hex_99.hex_de.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_eval_second_point_rename
import Theorems.hex_d8.hex_35.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_gaugeBilinearTerm_eq_neg_double_sum


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Conj
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ ReciprocityTheory.ChartRestriction.G.TB ReciprocityTheory.ChartRestriction.G.TB.WickVanishing
variable {R : Type} [CommRing R] {d : ℕ} {O : Type} [CommRing O] [StarRing O]
variable (k : Type) [CommRing k] [Algebra ℚ k] [Algebra R k]
namespace GlobalTheory.CompanionTheory.Ar.Conj
theorem _root_.solution (B : FB R d O) (h : PS k 2 d) (hc : B.IsCanonGauge k h) (a : O) (i j : Fin d) :
    algebraMap R k (coeff (Finsupp.single ((0 : Fin 2), j) 1 + Finsupp.single ((1 : Fin 2), i) 1) (B.ad a)) =
      ((dAct k B (star a)).transpose * sg1 k h - sg1 k h * dAct k B a) i j := by
  have k0 : ∀ i', constantCoeff (comp1 (B.actK k a) (pt k d 0 : Pt k 2 d) i') = 0 := fun i' => by
    have : comp1 (B.actK k a) (pt k d 0 : Pt k 2 d) i' = rename (eXv d) (B.actK k a i') := eval_first_point_rename _
    rw [this, constantCoeff_rename, const_actK]
  have k1 : ∀ i', constantCoeff (comp1 (B.actK k (star a)) (pt k d 1 : Pt k 2 d) i') = 0 := fun i' => by
    have : comp1 (B.actK k (star a)) (pt k d 1 : Pt k 2 d) i' = rename (eZ d) (B.actK k (star a) i') :=
      eval_second_point_rename _
    rw [this, constantCoeff_rename, const_actK]
  have kX : ∀ (j' : Fin 2) (i' : Fin d), constantCoeff (pt k d j' i' : PS k 2 d) = 0 :=
    fun j' i' => constantCoeff_X _
  have c1 : ∀ j' i',
      constantCoeff ((![comp1 (B.actK k a) (pt k d 0), pt k d 1] : Fin 2 → Pt k 2 d) j' i') = 0 := by
    intro j' i'
    fin_cases j'
    exacts [k0 i', kX 1 i']
  have c2 : ∀ j' i',
      constantCoeff ((![pt k d 0, comp1 (B.actK k (star a)) (pt k d 1)] : Fin 2 → Pt k 2 d) j' i') = 0 := by
    intro j' i'
    fin_cases j'
    exacts [kX 0 i', k1 i']
  have hord : ∀ e : Fin 2 × Fin d →₀ ℕ, e.degree < 2 →
      coeff e (ev (n := 2) ![comp1 (B.actK k a) (pt k d 0), pt k d 1] h -
        ev (n := 2) ![pt k d 0, comp1 (B.actK k (star a)) (pt k d 1)] h) = 0 := fun e he => by
    rw [map_sub, coeff_ev_low B h hc _ c1 e he, coeff_ev_low B h hc _ c2 e he, sub_zero]
  have e := congrArg (coeff (Finsupp.single ((0 : Fin 2), j) 1 + Finsupp.single ((1 : Fin 2), i) 1)) (hc.ad a)
  rw [coeff_expS_two _ hord _ (degree_xz j i), map_sub, coeff_ad_side1 B h hc a i j, coeff_ad_side2 B h hc a i j,
    coeff_map] at e
  rw [e]
  simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply, gaugeBilinearTerm_eq_neg_double_sum, neg_mul, mul_neg,
    Finset.sum_neg_distrib, mul_comm (dAct k B (star a) _ i)]
  ring
end GlobalTheory.CompanionTheory.Ar.Conj
