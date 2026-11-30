-- Prove2me | solution 1 for Formalism.MainNotions.BesselShellMomentBounds.shell_energy_bound_of_one_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T19:59:53.607512+00:00
-- url     : https://prove2.me/submissions/d07f13cd-1f8e-4937-97d2-dbd874b691b2

import Definitions.hex_58.hex_7a.Def_Formalism_FlagUnipotentLattices_AlgebraicIdentityHigherDegree
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_c4.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_OnePlaceEstimates
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_af.hex_b7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RotatedWeightedBound
import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds
import Theorems.hex_d2.hex_03.Thm_Formalism_MainNotions_BesselShellMomentBounds_quot_conc
import Theorems.hex_b8.hex_f4.Thm_Formalism_MainNotions_BesselShellMomentBounds_sizes
import Theorems.hex_f0.hex_f1.Thm_Formalism_MainNotions_BesselShellMomentBounds_ofReal_norm_sq
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_ee.hex_79.Thm_Formalism_HermitianLatticeCounting_Final_ExpansionTerms_abstract_iteration_theorem
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_86.hex_00.Thm_Formalism_ThetaLiftIndependence_GaussOperatorLemmas_core
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset
open scoped InnerProductSpace
set_option linter.unusedVariables false
open Formalism Formalism.MainNotions Formalism.MainNotions.BesselShellMomentBounds
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions Formalism.MainNotions.OnePlaceEstimates Formalism.MainNotions.S.Pv.Frames
namespace Formalism.MainNotions.BesselShellMomentBounds
theorem _root_.solution (D : D7) (Ch Cg Cq Cs C1 : ℝ) (hCg : 1 ≤ Cg) (hCs : 0 ≤ Cs) (hC1 : 2 * Cs ≤ C1)
    (hSm : ShellSmooth D) (hMe : PhMeas D) (hst : ShellEnergyOneStep D Ch Cg Cq Cs) : ShellEnergyBound D Ch Cg Cq C1 := by
  intro L lam0 ka b bv Bf μG μS νq P w j H hl q a ha
  obtain ⟨hLoc, hbv, hShape, hBes, hG, hS, hQ, hnorm, hCay, hw, hw0⟩ := id H
  obtain ⟨hn2, hnbv, hbvb, hka, hkinv, hT⟩ := sizes D Ch Cg hCg L lam0 ka b bv hLoc hbv hShape
  obtain ⟨ι, hι, Eop, hE1, hE2, hE3⟩ :=
    hst L lam0 ka b bv Bf μG μS νq P ⟨hLoc, hbv, hShape, hBes, hG, hS, hQ, hnorm, hCay⟩ hl
  have hconc := quot_conc L.z μG μS νq hG hS hQ
  have hae : ∀ᵐ x ∂νq, Matrix.of x ∈ UH (Hpk D.R.k D.R.rS) := by
    rw [ae_iff]; exact hconc
  set n : ℝ := ((2 * D.R.rS + D.R.k + 1 : ℕ) : ℝ) with hn
  have hb0 : 0 ≤ b := by linarith
  let UHs : Set (Mt D.R.k D.R.rS) := {x | Matrix.of x ∈ UH (Hpk D.R.k D.R.rS)}
  let W := {v : L.Hs // ∃ j, v ∈ shell L P j}
  let Eop' : ι → W → W := fun i v => ⟨Eop i v.1, v.2.choose + 2, hE1 i _ v.1 v.2.choose_spec⟩
  let f : L.Hs → Mt D.R.k D.R.rS → ℝ := fun v => Set.indicator UHs (fun x => ‖Bf (L.σ (Matrix.of x) v)‖)
  let Ph : W → Mt D.R.k D.R.rS → ENNReal := fun v x => ENNReal.ofReal ((f v.1 x) ^ 2)
  let rat : Mt D.R.k D.R.rS → ℝ := fun x =>
    la D L ⟨a + 1, by omega⟩ (Matrix.of x) / la D L ⟨a, by omega⟩ (Matrix.of x)
  let κ : Mt D.R.k D.R.rS → ENNReal := fun x => ENNReal.ofReal ((ka * rat x) ^ 2)
  let Nw : W → ENNReal := fun v => ENNReal.ofReal (‖v.1‖ ^ 2)
  let Fil : ℕ → Set W := fun j => {v | v.1 ∈ shell L P j}
  let c : ℕ → ENNReal := fun j => ENNReal.ofReal ((Cs * n ^ 2 * (b + j)) ^ 2)
  have hsmooth : ∀ v : W, v.1 ∈ smoothVecs (k := D.R.k) (r := D.R.rS) L.σ := fun v =>
    hSm L P _ hCay v.1 v.2.choose_spec
  have hfin : ∀ (v : L.Hs) x, x ∈ UHs → f v x = ‖Bf (L.σ (Matrix.of x) v)‖ := fun v x hx =>
    Set.indicator_of_mem hx _
  have hfout : ∀ (v : L.Hs) x, x ∉ UHs → f v x = 0 := fun v x hx => Set.indicator_of_notMem hx _
  have h1 : ∀ v, Measurable (Ph v) := fun v => ((hMe L Bf v.1 hBes (hsmooth v)).pow_const 2).ennreal_ofReal
  have h2 : ∀ v, ∫⁻ x, Ph v x ∂νq = Nw v := by
    intro v
    have e := hnorm v.1 (hsmooth v)
    show ∫⁻ x, Ph v x ∂νq = ENNReal.ofReal (‖v.1‖ ^ 2)
    rw [ofReal_norm_sq, ← e]
    refine lintegral_congr_ae ?_
    filter_upwards [hae] with x hx
    show ENNReal.ofReal ((f v.1 x) ^ 2) = _
    rw [hfin v.1 x hx, ofReal_norm_sq]
  have h3 : ∀ v x, κ x * Ph v x ≤ ∑ i, Ph (Eop' i v) x := by
    intro v x
    by_cases hx : x ∈ UHs
    · show ENNReal.ofReal ((ka * rat x) ^ 2) * ENNReal.ofReal ((f v.1 x) ^ 2) ≤
        ∑ i, ENNReal.ofReal ((f (Eop i v.1) x) ^ 2)
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_sum_of_nonneg (fun i _ => by positivity)]
      apply ENNReal.ofReal_le_ofReal
      rw [hfin v.1 x hx]
      simp only [hfin _ x hx]
      have := hE3 a ha _ v.1 v.2.choose_spec (Matrix.of x) hx
      rw [mul_div_assoc] at this
      exact this
    · show ENNReal.ofReal ((ka * rat x) ^ 2) * ENNReal.ofReal ((f v.1 x) ^ 2) ≤ _
      rw [hfout v.1 x hx]
      simp
  have h4 : ∀ i j v, v ∈ Fil j → Eop' i v ∈ Fil (j + 2) := fun i j v hv => hE1 i j v.1 hv
  have h5 : ∀ j v, v ∈ Fil j → ∑ i, Nw (Eop' i v) ≤ c j * Nw v := by
    intro j v hv
    show ∑ i, ENNReal.ofReal (‖Eop i v.1‖ ^ 2) ≤
      ENNReal.ofReal ((Cs * n ^ 2 * (b + j)) ^ 2) * ENNReal.ofReal (‖v.1‖ ^ 2)
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_sum_of_nonneg (fun i _ => by positivity)]
    exact ENNReal.ofReal_le_ofReal (hE2 j v.1 hv)
  have core := Formalism.HermitianLatticeCounting.Final.ExpansionTerms.abstract_iteration_theorem (Mt D.R.k D.R.rS) W ι νq Eop' Ph κ Nw Fil c h1 h2 h3 h4 h5 q j
    ⟨w, j, hw⟩ hw

  have hwpos : 0 < ‖w‖ ^ 2 := by positivity
  have hN0 : ENNReal.ofReal (‖w‖ ^ 2) ≠ 0 := (ENNReal.ofReal_pos.mpr hwpos).ne'
  have hNt : ENNReal.ofReal (‖w‖ ^ 2) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hkq : 0 < ka ^ (2 * q) := by positivity
  have hA0 : ENNReal.ofReal (ka ^ (2 * q)) ≠ 0 := (ENNReal.ofReal_pos.mpr hkq).ne'
  have hAt : ENNReal.ofReal (ka ^ (2 * q)) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hI : ENNReal.ofReal (ka ^ (2 * q)) *
      ∫⁻ x, ENNReal.ofReal (rat x ^ (2 * q)) * (‖Bf (L.σ (Matrix.of x) w)‖₊ : ENNReal) ^ 2 ∂νq =
      ∫⁻ x, κ x ^ q * Ph ⟨w, j, hw⟩ x ∂νq := by
    rw [← lintegral_const_mul' _ _ hAt]
    refine lintegral_congr_ae ?_
    filter_upwards [hae] with x hx
    show _ = ENNReal.ofReal ((ka * rat x) ^ 2) ^ q * ENNReal.ofReal ((f w x) ^ 2)
    rw [hfin w x hx, ofReal_norm_sq, ← ENNReal.ofReal_pow (by positivity), ← mul_assoc,
      ← ENNReal.ofReal_mul hkq.le]
    congr 2
    rw [← pow_mul, mul_pow]
  have hprod : (∏ i ∈ Finset.range q, c (j + 2 * i)) ≤ ENNReal.ofReal ((C1 * n ^ 2 * (b + j + q)) ^ (2 * q)) := by
    show (∏ i ∈ Finset.range q, ENNReal.ofReal ((Cs * n ^ 2 * (b + ((j + 2 * i : ℕ) : ℝ))) ^ 2)) ≤ _
    rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => by positivity)]
    apply ENNReal.ofReal_le_ofReal
    calc ∏ i ∈ Finset.range q, (Cs * n ^ 2 * (b + ((j + 2 * i : ℕ) : ℝ))) ^ 2
        ≤ ∏ _i ∈ Finset.range q, (C1 * n ^ 2 * (b + j + q)) ^ 2 := by
          refine Finset.prod_le_prod (fun i _ => by positivity) fun i hi => ?_
          have hiq : (i : ℝ) ≤ q := by exact_mod_cast (Finset.mem_range.mp hi).le
          apply pow_le_pow_left₀ (by positivity)
          have hn0 : 0 ≤ n ^ 2 := by positivity
          have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
          have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg _
          push_cast
          calc Cs * n ^ 2 * (b + (j + 2 * i)) ≤ Cs * n ^ 2 * (2 * (b + j + q)) := by
                apply mul_le_mul_of_nonneg_left _ (by positivity); linarith
            _ = 2 * Cs * n ^ 2 * (b + j + q) := by ring
            _ ≤ C1 * n ^ 2 * (b + j + q) := by
                apply mul_le_mul_of_nonneg_right _ (by positivity)
                exact mul_le_mul_of_nonneg_right hC1 hn0
      _ = (C1 * n ^ 2 * (b + j + q)) ^ (2 * q) := by
          rw [Finset.prod_const, Finset.card_range, ← pow_mul]
  have hI2 : ∫⁻ x, ENNReal.ofReal (rat x ^ (2 * q)) * (‖Bf (L.σ (Matrix.of x) w)‖₊ : ENNReal) ^ 2 ∂νq ≤
      (ENNReal.ofReal (ka ^ (2 * q)))⁻¹ *
        (ENNReal.ofReal ((C1 * n ^ 2 * (b + j + q)) ^ (2 * q)) * ENNReal.ofReal (‖w‖ ^ 2)) := by
    rw [← ENNReal.mul_le_iff_le_inv hA0 hAt, hI]
    exact le_trans core (mul_le_mul_left hprod _)
  show (ENNReal.ofReal (‖w‖ ^ 2))⁻¹ *
      ∫⁻ x, ENNReal.ofReal (rat x ^ (2 * q)) * (‖Bf (L.σ (Matrix.of x) w)‖₊ : ENNReal) ^ 2 ∂νq ≤ _
  calc (ENNReal.ofReal (‖w‖ ^ 2))⁻¹ *
      ∫⁻ x, ENNReal.ofReal (rat x ^ (2 * q)) * (‖Bf (L.σ (Matrix.of x) w)‖₊ : ENNReal) ^ 2 ∂νq
      ≤ (ENNReal.ofReal (‖w‖ ^ 2))⁻¹ * ((ENNReal.ofReal (ka ^ (2 * q)))⁻¹ *
        (ENNReal.ofReal ((C1 * n ^ 2 * (b + j + q)) ^ (2 * q)) * ENNReal.ofReal (‖w‖ ^ 2))) :=
        mul_le_mul_right hI2 _
    _ = (ENNReal.ofReal (ka ^ (2 * q)))⁻¹ * ENNReal.ofReal ((C1 * n ^ 2 * (b + j + q)) ^ (2 * q)) *
        ((ENNReal.ofReal (‖w‖ ^ 2))⁻¹ * ENNReal.ofReal (‖w‖ ^ 2)) := by ring
    _ = (ENNReal.ofReal (ka ^ (2 * q)))⁻¹ * ENNReal.ofReal ((C1 * n ^ 2 * (b + j + q)) ^ (2 * q)) := by
        rw [ENNReal.inv_mul_cancel hN0 hNt, mul_one]
    _ = ENNReal.ofReal ((C1 * n ^ 2 * (b + j + q) / ka) ^ (2 * q)) := by
        rw [← ENNReal.ofReal_inv_of_pos hkq, ← ENNReal.ofReal_mul (inv_pos.mpr hkq).le, div_pow]
        congr 1
        rw [div_eq_mul_inv, mul_comm]
end Formalism.MainNotions.BesselShellMomentBounds
