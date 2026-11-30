-- Prove2me | solution 1 for GlobalTheory.Mean4O.polySize_of_tie
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T03:07:58.579864+00:00
-- url     : https://prove2.me/submissions/a3f9f556-b0ff-412c-8678-5391f0287b50

import Mathlib
import Definitions.hex_7f.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FirstChernLeviEqConstant
import Definitions.hex_a8.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MvPolynomialEqZeroOfIsOpen
import Definitions.hex_af.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GapNonnegOfDominant
import Definitions.hex_53.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightsOfParts
import Definitions.hex_71.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SizePositiveHeightsOfTie
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_Mean4_coeff_le_of_eval_le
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
open GlobalTheory GlobalTheory.Mean4O
namespace GlobalTheory.Mean4O
theorem _root_.solution (D : D7) (Y : ShimX D.what₂.Tau) (T : Real0 Y) (A : SlopeTestRemainingChoices Y) (Φ : ℝ → Fn Y) (hd : TieDeg T)
    (hp : TiePs T A) (hl : LimFam Φ) (hv : VertBd T) : PolySize A Φ := by
  obtain ⟨C, hC⟩ := hv
  let U : Set (Option (D.what₂.Tau × Fin Y.N) → ℝ) :=
    {x | (0 < x none ∧ x none < 1) ∧ (∀ y, |x (some y)| < 1) ∧
      ∀ τ (a b : Fin Y.N), a < b → x (some (τ, b)) < x (some (τ, a))}
  have hU : IsOpen U := by
    have h1 : IsOpen {x : Option (D.what₂.Tau × Fin Y.N) → ℝ | 0 < x none ∧ x none < 1} :=
      (isOpen_lt continuous_const (continuous_apply _)).inter (isOpen_lt (continuous_apply _) continuous_const)
    have h2 : IsOpen {x : Option (D.what₂.Tau × Fin Y.N) → ℝ | ∀ y, |x (some y)| < 1} := by
      rw [Set.ofPred_forall]
      exact isOpen_iInter_of_finite fun y => isOpen_lt (continuous_apply _).abs continuous_const
    have h3 : IsOpen {x : Option (D.what₂.Tau × Fin Y.N) → ℝ |
        ∀ τ (a b : Fin Y.N), a < b → x (some (τ, b)) < x (some (τ, a))} := by
      simp only [Set.ofPred_forall]
      exact isOpen_iInter_of_finite fun τ => isOpen_iInter_of_finite fun a => isOpen_iInter_of_finite fun b =>
        isOpen_iInter_of_finite fun _ => isOpen_lt (continuous_apply _) (continuous_apply _)
    exact h1.inter (h2.inter h3)
  have hne : U.Nonempty := by
    refine ⟨fun o => o.elim (1 / 2) (fun y => 1 / (((y.2 : ℕ) : ℝ) + 2)), ⟨by simp, by simp; norm_num⟩, ?_, ?_⟩
    · intro y
      have : (0 : ℝ) ≤ ((y.2 : ℕ) : ℝ) := Nat.cast_nonneg _
      simp only [Option.elim]
      rw [abs_of_pos (by positivity), div_lt_one (by positivity)]
      linarith
    · intro τ a b hab
      have : ((a : ℕ) : ℝ) < ((b : ℕ) : ℝ) := by exact_mod_cast hab
      simp only [Option.elim]
      exact one_div_lt_one_div_of_lt (by positivity) (by linarith)
  obtain ⟨K, hK0, hK⟩ := GlobalTheory.Mean4.coeff_le_of_eval_le (Option (D.what₂.Tau × Fin Y.N)) (dimY Y + 1) U hU hne
  have hb : ∀ c, ∃ M : ℝ, 0 ≤ M ∧ ∀ m, |(A.Ps 2 c).coeff m| ≤ M := by
    intro c
    refine ⟨∑ m ∈ (A.Ps 2 c).support, |(A.Ps 2 c).coeff m|, Finset.sum_nonneg fun _ _ => abs_nonneg _, fun m => ?_⟩
    by_cases hm : m ∈ (A.Ps 2 c).support
    · exact Finset.single_le_sum (f := fun m => |(A.Ps 2 c).coeff m|) (fun _ _ => abs_nonneg _) hm
    · rw [notMem_support_iff.1 hm, abs_zero]
      exact Finset.sum_nonneg fun _ _ => abs_nonneg _
  choose M hM0 hM using hb
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨K * C + (∑ c, M c) / Real.log 2, fun B hB => ⟨fun c => ⟨(hp B hB c).1, fun m => ?_⟩, fun u => ?_⟩⟩
  · have h1 : |(A.Ps B c - A.Ps 2 c).coeff m| ≤ K * (C * Real.log B) := by
      refine hK _ _ ((totalDegree_sub _ _).trans (max_le (hp B hB c).1 (hp 2 le_rfl c).1)) (fun x hx => ?_) m
      obtain ⟨⟨hx0, hx1⟩, hx2, hx3⟩ := hx
      let u : Wt Y := fun τ i => x (some (τ, i))
      have hx : x = fun o => o.elim (x none) (fun y => u y.1 y.2) := by
        funext o; cases o <;> rfl
      have he : eval x (A.Ps B c - A.Ps 2 c) = evS Y (A.Ps B c) u (x none) - evS Y (A.Ps 2 c) u (x none) := by
        rw [map_sub]; unfold evS; rw [← hx]
      rw [he]
      have hdom : Dominant Y u := by
        intro τ a b hab
        rcases hab.eq_or_lt with h | h
        · rw [h]
        · exact (hx3 τ a b h).le
      have hn : ‖u‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 fun τ =>
        (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => (hx2 (τ, i)).le
      refine le_of_tendsto (((hp B hB c).2 u (x none)).sub ((hp 2 le_rfl c).2 u (x none))).abs ?_
      filter_upwards [eventually_ge_atTop (Real.exp 2)] with R hR
      exact hC B hB c u hdom hn _ ⟨hx0.le, hx1.le⟩ R hR
    have h2 : M c ≤ ∑ c, M c := Finset.single_le_sum (fun c _ => hM0 c) (Finset.mem_univ c)
    have h3 : Real.log 2 ≤ Real.log B := Real.log_le_log (by norm_num) hB
    have h4 : ∑ c, M c ≤ (∑ c, M c) / Real.log 2 * Real.log B := by
      have := mul_le_mul_of_nonneg_left h3 (div_nonneg ((hM0 c).trans h2) hl2.le)
      rwa [div_mul_cancel₀ _ hl2.ne'] at this
    rw [coeff_sub] at h1
    have h5 := hM c m
    have h6 := abs_add_le (coeff m (A.Ps B c) - coeff m (A.Ps 2 c)) (coeff m (A.Ps 2 c))
    rw [sub_add_cancel] at h6
    nlinarith
  · have h1 : Tendsto (fun R => ∑ c, T.fR B c u 0 R) atTop (𝓝 (∑ c, evS Y (A.Ps B c) u 0)) :=
      tendsto_finsetSum _ fun c _ => (hp B hB c).2 u 0
    refine tendsto_nhds_unique h1 ((hl B hB _).congr' ?_)
    filter_upwards [eventually_ge_atTop (Real.exp 2)] with R hR
    exact hd B hB R hR u
end GlobalTheory.Mean4O
