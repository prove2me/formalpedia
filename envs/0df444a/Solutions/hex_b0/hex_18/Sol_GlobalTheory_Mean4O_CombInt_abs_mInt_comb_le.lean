-- Prove2me | solution 1 for GlobalTheory.Mean4O.CombInt.abs_mInt_comb_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T03:15:12.277259+00:00
-- url     : https://prove2.me/submissions/1f6ddcfe-c0b1-48ed-bd13-ea0dfd5299fc

import Mathlib
import Definitions.hex_7f.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FirstChernLeviEqConstant
import Definitions.hex_d3.hex_c6.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PotentialContDiffAt
import Definitions.hex_61.hex_82.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_LocDens
import Definitions.hex_82.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedIntegralContinuityEstimate
import Theorems.hex_5d.hex_88.Thm_GlobalTheory_Mean4O_CombInt_hessC_comb
import Theorems.hex_90.hex_09.Thm_GlobalTheory_Mean4O_CombInt_maDens_comb
import Theorems.hex_4a.hex_80.Thm_GlobalTheory_Mean4O_CombInt_listForm_contDiffAt
import Theorems.hex_e1.hex_03.Thm_GlobalTheory_Mean4O_CombInt_listForm_dens_nonneg
import Theorems.hex_e4.hex_f1.Thm_GlobalTheory_Mean4O_CombInt_ae_notMem
import Theorems.hex_f7.hex_a9.Thm_GlobalTheory_Mean4O_CombInt_integrable_mass
import Theorems.hex_6e.hex_a5.Thm_GlobalTheory_Mean4O_CombInt_integrable_tail
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_90.hex_8e.Thm_ReciprocityTheory_AnForm_M_potential_contDiffAt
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
open MvPolynomial Formalism.DegreeFormula Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.MainNotions.WeightThresholdDefs Filter Topology Classical
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.FlagPoly GlobalTheory.FlagAr GlobalTheory.Mean4 GlobalTheory.Mean4O
open MeasureTheory
open scoped ComplexOrder Matrix
open GlobalTheory GlobalTheory.Mean4O GlobalTheory.Mean4O.CombInt
variable {e : ℕ} {X : Type} [TopologicalSpace X] {A : FinHolAtlas e X} {Z : Set X} {r : X → ℝ} {Om : LocPot X}
namespace GlobalTheory.Mean4O.CombInt
theorem _root_.solution : ∀ (e : ℕ) (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X] (A : FinHolAtlas e X) (Z : Set X) (r : X → ℝ) (Om : LocPot X), IsBd A Z r Om → ∀ (K C : ℝ), 0 ≤ K → Tail A Z r Om K C → ∀ (P : Fin e → LocPot X) (g : X → ℝ) (ε a R : ℝ), (∀ i, Comb A Z r Om K (P i)) → Continuous g → 0 ≤ ε → 0 ≤ a → Real.exp 1 ≤ R → (∀ x, x ∉ Z → r x ≤ R → |g x| ≤ ε) → (∀ x, x ∉ Z → R ≤ r x → |g x| ≤ a * Real.log (r x)) → |mInt A P g| ≤ (3 * K) ^ e * (ε * C + a * (C * Real.log R ^ (e + 1) / R)) := by
  intro e X _ _ _ A Z r Om hb K C hK hTail P g ε a R hP _ hε ha hR hg1 hg2
  choose T c hTc hlev using fun i => (hP i).2
  have hT : ∀ s : Fin e → Fin 3, ∀ i, ListForm A Z r Om K (T i (s i)) := fun s i => (hTc i (s i)).1
  have key : |mInt A P g| ≤ ∑ s : Fin e → Fin 3, K ^ e *
      (ε * mInt A (fun i => T i (s i)) (cut Z Set.univ fun _ => 1) +
        a * mInt A (fun i => T i (s i)) (cut Z {x | R ≤ r x} fun x => Real.log (r x))) := by
    unfold mInt
    split_ifs with h
    swap
    · simp
    unfold integralWith
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    rw [Finset.sum_comm]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    have i0 := fun s => integrable_mass hb h.some (hTail _ (hT s)).1 j
    have i1 := fun s => integrable_tail hb h.some (hTail _ (hT s)).1 R j
    have i2 := fun s => (((i0 s).const_mul ε).add ((i1 s).const_mul a)).const_mul (K ^ e)
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (integrable_finset_sum Finset.univ fun s _ => i2 s) ?_).trans (le_of_eq ?_)
    · filter_upwards [ae_notMem hb j] with y hy
      have hd : locDens A P j y = ∑ s : Fin e → Fin 3, (∏ i, c i (s i)) * locDens A (fun i => T i (s i)) j y :=
        maDens_comb _ (fun i l y' => (T i l).φ ((A.chart j).symm y) ((A.chart j).symm y')) c y fun i =>
          hessC_comb _ _ _ _ (potential_contDiffAt A _ (hP i).1 j hy.1)
            (fun l => listForm_contDiffAt hb.1 (hTc i l).1 j hy.1 hy.2) (hlev i j y hy.1 hy.2)
      rw [hd, Finset.mul_sum, Real.norm_eq_abs]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ => ?_)
      have hd0 := listForm_dens_nonneg hb.1 (hT s) j hy.1 hy.2
      have hχ := h.some.nonneg j ((A.chart j).symm y)
      have hc : |∏ i, c i (s i)| ≤ K ^ e := by
        rw [Finset.abs_prod]
        refine (Finset.prod_le_prod (fun i _ => abs_nonneg _) fun i _ => (hTc i (s i)).2).trans (by simp)
      have hg : |g ((A.chart j).symm y)| ≤ ε * cut Z Set.univ (fun _ => 1) ((A.chart j).symm y) +
          a * cut Z {x | R ≤ r x} (fun x => Real.log (r x)) ((A.chart j).symm y) := by
        have := hy.2
        by_cases hr : R ≤ r ((A.chart j).symm y)
        · have := hg2 _ hy.2 hr
          simp [cut, *]
          linarith
        · have := hg1 _ hy.2 (le_of_not_ge hr)
          simp [cut, *]
      simp only [Pi.add_apply]
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hd0, abs_of_nonneg hχ]
      calc _ ≤ h.some.χ j ((A.chart j).symm y) * (ε * cut Z Set.univ (fun _ => 1) ((A.chart j).symm y) +
          a * cut Z {x | R ≤ r x} (fun x => Real.log (r x)) ((A.chart j).symm y)) *
            (K ^ e * locDens A (fun i => T i (s i)) j y) := by
            gcongr
            exact mul_nonneg hχ ((abs_nonneg _).trans hg)
        _ = _ := by ring
    · rw [integral_finset_sum _ fun s _ => i2 s]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [integral_const_mul]
      simp only [Pi.add_apply]
      rw [integral_add ((i0 s).const_mul ε) ((i1 s).const_mul a), integral_const_mul, integral_const_mul]
  refine key.trans ?_
  refine (Finset.sum_le_sum (g := fun _ => K ^ e * (ε * C + a * (C * Real.log R ^ (e + 1) / R))) fun s _ => ?_).trans
    (le_of_eq ?_)
  · have h1 := (hTail _ (hT s)).2.1
    have h2 := (hTail _ (hT s)).2.2 R hR
    gcongr
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_fin, Finset.prod_const, nsmul_eq_mul,
      mul_pow]
    push_cast
    ring
end GlobalTheory.Mean4O.CombInt
