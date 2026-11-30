-- Prove2me | solution 1 for GlobalTheory.SplitConst.constants_bounded_sq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T10:25:40.969667+00:00
-- url     : https://prove2.me/submissions/396ca064-da79-417a-8340-abada20d6858

import Mathlib
import Definitions.hex_25.hex_64.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_CarchAt
import Definitions.hex_ae.hex_6f.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_GamAt
import Definitions.hex_32.hex_40.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsBoundedByPowerOfAtLeastTwoInvD4ep0
import Definitions.hex_83.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_LogLeSelf
import Definitions.hex_8a.hex_de.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsPolynomialBoundRunConstantsDegreeFour
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_83.hex_aa.Thm_Formalism_FrobeniusOrbits_DiscrB_rdE
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_ae.hex_65.Thm_Formalism_L2_Pj_LawsCore_mul
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_a7.hex_c5.Thm_Formalism_MainNotions_WeightAlgebra_DomAt_mono
import Theorems.hex_f9.hex_da.Thm_Formalism_MainNotions_WeightFamilies_PointsLemma_mono
import Theorems.hex_31.hex_bc.Thm_Formalism_MainNotions_WeightFamilies_QBoundFamilyGivenPolynomials_mono
import Theorems.hex_a7.hex_5b.Thm_GlobalTheory_ArcPull_IsFibreIso_base
import Theorems.hex_07.hex_ad.Thm_GlobalTheory_HasQExpansion_add
import Theorems.hex_f8.hex_ab.Thm_GlobalTheory_HasQExpansion_const
import Theorems.hex_5d.hex_fc.Thm_GlobalTheory_HasQExpansion_mul
import Theorems.hex_ca.hex_b9.Thm_GlobalTheory_HasQExpansion_pow
import Theorems.hex_d8.hex_43.Thm_GlobalTheory_HasUnitLeadingExpansion_mul
import Theorems.hex_e0.hex_da.Thm_GlobalTheory_LiftsToDetOne_mul
import Theorems.hex_b0.hex_d8.Thm_GlobalTheory_LiftsToSymplectic_mul
import Theorems.hex_9d.hex_d0.Thm_GlobalTheory_SplitConst_PB_add
import Theorems.hex_51.hex_4f.Thm_GlobalTheory_SplitConst_PB_base
import Theorems.hex_16.hex_d0.Thm_GlobalTheory_SplitConst_PB_const
import Theorems.hex_5a.hex_90.Thm_GlobalTheory_SplitConst_PB_log_le
import Theorems.hex_12.hex_aa.Thm_GlobalTheory_SplitConst_PB_mono
import Theorems.hex_c4.hex_3b.Thm_GlobalTheory_SplitConst_PB_mul
import Theorems.hex_15.hex_2a.Thm_GlobalTheory_SplitConst_PB_pow
import Theorems.hex_bf.hex_60.Thm_GlobalTheory_SplitConst_PB_sqrt
import Theorems.hex_6f.hex_e8.Thm_GlobalTheory_SplitConst_isBoundedByPowerOfAtLeastTwo_inv_d4ep0
import Theorems.hex_bc.hex_70.Thm_GlobalTheory_SplitConst_rh_inv
import Theorems.hex_f9.hex_4c.Thm_GlobalTheory_SplitConst_rpow_le_self
import Theorems.hex_9c.hex_f1.Thm_GlobalTheory_TauTwist_IsScalarForm_mul
import Theorems.hex_be.hex_f9.Thm_GlobalTheory_TauTwist_IsScalarForm_pow
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_be.hex_bf.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_mono
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_f5.hex_db.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.FreeQuotientRank
open Formalism.L2.Pj Formalism.L2.PjFree Formalism.L2.Pj.QAt Formalism.L2.LamCM GlobalTheory GlobalTheory.ArcQ GlobalTheory.LamF GlobalTheory.ArcCM
open scoped LaurentSeries
open GlobalTheory GlobalTheory.SplitConst
namespace GlobalTheory.SplitConst
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r p0 g NA NC : ℕ) (c₁ w Z : ℝ), 3 ≤ r → 1 ≤ p0 → p0 ≤ r → 1 ≤ g → 1 ≤ NA → 1 ≤ NC → 0 < c₁ → 1 ≤ w → 1 ≤ Z → (fdeg E : ℝ) ≤ Z → (r : ℝ) ≤ Z → Real.log (dE E) ≤ Z → Real.log g ≤ Z → Real.log NA ≤ Z → Real.log NC ≤ Z → Real.log c₁ ≤ Z → Real.log w ≤ Z → Real.log (nQ E r g NA NC c₁ w) ≤ 200 * Z ^ 2 ∧ Real.log (LaQ E r p0 g NA NC c₁ w) ≤ 200 * Z ^ 2 := by
  intro E _ _ _ r p0 g NA NC c w Z hr hp hpr hg hNA hNC hc hw hZ hfZ hrZ hdZ hgZ hNAZ hNCZ hcZ hwZ
  have hZX : Z + 1 ≤ Real.exp Z := Real.add_one_le_exp Z
  set X := Real.exp Z with hXdef
  have hX : 2 ≤ X := by linarith
  have le_of_log : ∀ a : ℝ, 0 < a → Real.log a ≤ Z → a ≤ X := fun a ha h => (Real.log_le_iff_le_exp ha).1 h
  have hd : 1 ≤ dE E := by
    unfold dE
    have := NumberField.discr_ne_zero E
    have h2 : (1 : ℤ) ≤ |NumberField.discr E| := Int.one_le_abs this
    exact_mod_cast h2
  have hn : 2 ≤ Module.finrank ℚ E := by
    have h1 := Module.finrank_mul_finrank ℚ (NumberField.maximalRealSubfield E) E
    have h2 : Module.finrank (NumberField.maximalRealSubfield E) E = 2 := Algebra.IsQuadraticExtension.finrank_eq_two _ _
    have h3 : 0 < Module.finrank ℚ (NumberField.maximalRealSubfield E) := Module.finrank_pos
    rw [h2] at h1
    omega
  have hf : (1 : ℝ) ≤ fdeg E := by
    have : 1 ≤ fdeg E := by unfold fdeg; omega
    exact_mod_cast this
  have hg1 : (1 : ℝ) ≤ g := by exact_mod_cast hg
  have hNA1 : (1 : ℝ) ≤ NA := by exact_mod_cast hNA
  have hNC1 : (1 : ℝ) ≤ NC := by exact_mod_cast hNC
  have hd' := le_of_log _ (by linarith) hdZ
  have hg' := le_of_log _ (by linarith) hgZ
  have hNA' := le_of_log _ (by linarith) hNAZ
  have hNC' := le_of_log _ (by linarith) hNCZ
  have hc' := le_of_log _ hc hcZ
  have hw' := le_of_log _ (by linarith) hwZ
  have hf' : (fdeg E : ℝ) ≤ X := by linarith
  have pe := isBoundedByPowerOfAtLeastTwo_inv_d4ep0 hX hg1 hd hf hNA1 hNC1 hc hw hg' hd' hf' hNA' hNC' hc' hw'
  have ph := rh_inv hX hc hw hc' hw'
  have pd := PB.base hX (by linarith) hd'
  have pf := PB.base hX (by linarith) hf'
  have pNA := PB.base hX (by linarith) hNA'
  have pNC := PB.base hX (by linarith) hNC'
  have pr : PB X 1 ((r - 2 : ℕ) : ℝ) := by
    refine PB.base hX (by positivity) ?_
    have : ((r - 2 : ℕ) : ℝ) ≤ r := by exact_mod_cast Nat.sub_le r 2
    linarith
  have prd : PB X 1 (rdE E) :=
    pd.of_le (Real.rpow_nonneg (by linarith) _) (rpow_le_self hd (by
      have : 1 ≤ Module.finrank ℚ E := by omega
      exact_mod_cast this))
  have p1 : PB X 0 1 := PB.const hX 0 (by norm_num) (by norm_num)
  have p2 : PB X 1 2 := PB.const hX 1 (by norm_num) (by norm_num)
  have p4 : PB X 2 4 := PB.const hX 2 (by norm_num) (by norm_num)
  have p40 : PB X 6 40 := PB.const hX 6 (by norm_num) (by norm_num)
  have p1000 : PB X 10 1000 := PB.const hX 10 (by norm_num) (by norm_num)
  set ep := flowEpsilonBound g (dE E) (fdeg E) NA NC c w
  set rh := d6rh c w
  have hZ2 : Z ≤ Z ^ 2 := by nlinarith
  constructor
  · have pm := (((pf.mul (((p2.mul pf).mul pr).pow 3)).mul pd).mul pNA).mul ((pNC.pow 2).mul prd |>.mul pe).sqrt
    have py := (p1000.mul pm).mul ph
    have hy : 1000 * frameIndexBound r (fdeg E) (dE E) (rdE E) NA NC ep / rh =
        1000 * ((fdeg E : ℝ) * (2 * (fdeg E : ℝ) * ((r - 2 : ℕ) : ℝ)) ^ 3 * dE E * NA * √((NC : ℝ) ^ 2 * rdE E * ep⁻¹)) * rh⁻¹ := by
      unfold frameIndexBound
      rw [div_eq_mul_inv, div_eq_mul_inv, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
    rw [← hy] at py
    have pn : PB X 100 (nQ E r g NA NC c w : ℝ) := by
      refine (((py.add p1).add p1).mono (by norm_num)).of_le (by positivity) ?_
      unfold nQ
      push_cast
      have := Nat.ceil_lt_add_one py.2.1
      linarith
    have := pn.log_le (by unfold nQ; positivity)
    push_cast at this
    nlinarith
  · have pmu := ((p4.mul ((pf.mul pr).pow 3)).mul pd).mul pe.sqrt
    have pb := ((p2.mul (((p4.mul pr.sqrt).mul pmu).mul (p40.mul ph))).mono (j := 100) (by norm_num)).pow (2 * p0 - 1)
    have hy : d6La r p0 (fdeg E) (dE E) ep rh =
        (2 * (4 * √((r - 2 : ℕ) : ℝ) * (4 * ((fdeg E : ℝ) * ((r - 2 : ℕ) : ℝ)) ^ 3 * dE E * √(ep⁻¹)) * (40 * rh⁻¹))) ^
          (2 * p0 - 1) := by
      unfold d6La ReciprocityTheory.MultiplicativeHeights.approxR d5mu
      rw [div_eq_mul_inv _ (rh / 40), inv_div, div_eq_mul_inv 40, div_eq_mul_inv, ← Real.sqrt_inv]
    rw [← hy] at pb
    have pL : PB X (100 * (2 * p0 - 1)) (LaQ E r p0 g NA NC c w) := by
      unfold LaQ
      rcases max_choice (1 : ℝ) _ with h | h <;> rw [h]
      · exact p1.mono (Nat.zero_le _)
      · exact pb
    have h1 := pL.log_le (lt_of_lt_of_le one_pos (le_max_left _ _))
    have h2 : ((100 * (2 * p0 - 1) : ℕ) : ℝ) ≤ 200 * r := by
      have : 100 * (2 * p0 - 1) ≤ 200 * r := by omega
      exact_mod_cast this
    have h3 : ((100 * (2 * p0 - 1) : ℕ) : ℝ) * Z ≤ (200 * Z) * Z :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    nlinarith
end GlobalTheory.SplitConst
