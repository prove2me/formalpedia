-- Prove2me | solution 1 for GlobalTheory.Mean4O.InterpFam.comb_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T14:13:52.798821+00:00
-- url     : https://prove2.me/submissions/4e797b61-985d-47a7-a400-3beb690d9e3f

import Mathlib
import Definitions.hex_7f.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FirstChernLeviEqConstant
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_1c.hex_8d.Def_ReciprocityTheory_AnalyticForms_LeviForms_TailBoundA
import Definitions.hex_a2.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwiceDifferentiableOfPotential
import Theorems.hex_45.hex_4b.Thm_GlobalTheory_Mean4O_InterpFam_twice_differentiable_of_potential
import Theorems.hex_31.hex_be.Thm_GlobalTheory_Mean4O_InterpFam_twice_differentiable_off_set
import Theorems.hex_7d.hex_d7.Thm_GlobalTheory_Mean4O_InterpFam_TwiceDifferentiableInChart_add
import Theorems.hex_b6.hex_0b.Thm_GlobalTheory_Mean4O_InterpFam_lv_add
import Theorems.hex_24.hex_4e.Thm_GlobalTheory_Mean4O_InterpFam_lv_rsmul
import Theorems.hex_3a.hex_51.Thm_GlobalTheory_Mean4O_InterpFam_lv_zero
import Theorems.hex_9b.hex_4d.Thm_GlobalTheory_Mean4O_InterpFam_lv_fun
import Theorems.hex_a4.hex_87.Thm_GlobalTheory_Mean4O_InterpFam_lv_nonneg
import Theorems.hex_69.hex_fc.Thm_GlobalTheory_Mean4O_InterpFam_LvBd_mono
import Theorems.hex_fe.hex_31.Thm_GlobalTheory_Mean4O_InterpFam_exists_lvBd
import Theorems.hex_bb.hex_c9.Thm_GlobalTheory_Mean4O_InterpFam_LvBd_psh
import Theorems.hex_da.hex_11.Thm_GlobalTheory_Mean4O_InterpFam_toBot_of_le
import Theorems.hex_c0.hex_24.Thm_GlobalTheory_Mean4O_InterpFam_one_le_log
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_ff.hex_38.Thm_ReciprocityTheory_AnForm_M_isPotentialAdd
import Theorems.hex_37.hex_76.Thm_ReciprocityTheory_AnForm_M_isPotentialRsmul
import Theorems.hex_e5.hex_2a.Thm_ReciprocityTheory_AnForm_M_isPotential_ofFun
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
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
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply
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
noncomputable section
open GlobalTheory GlobalTheory.Mean4O GlobalTheory.Mean4O.InterpFam
variable {e : ℕ} {X : Type} [TopologicalSpace X] {A : FinHolAtlas e X}
namespace GlobalTheory.Mean4O.InterpFam
theorem _root_.solution [CompactSpace X] {Z : Set X} {r : X → ℝ} {Om : LocPot X} (hbd : IsBd A Z r Om)
    {a b : LocPot X} {p : X → ℝ} (ha : IsPotential A a) (hap : IsPsh A a) (hb : IsPoin A Z r b p)
    (K₀ C₁ C₂ : ℝ) (hK₀ : 0 ≤ K₀) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) :
    ∃ K₁ : ℝ, ∀ K, K₁ ≤ K → ∀ (θ : LocPot X) (g : X → ℝ) (t : ℝ), IsPotential A θ → LvBd A Om K₀ θ → A.Smooth g →
      (∀ x, x ∉ Z → |g x| ≤ C₁ * Real.log (r x)) → t ≤ C₂ →
      PshOff A Z (θ + LocPot.ofFun g + (b + LocPot.ofFun p).rsmul t) → ∀ s ∈ Set.Icc (0 : ℝ) 1,
      Comb A Z r Om K (θ + a.rsmul s + LocPot.ofFun g) := by
  obtain ⟨hZ, -, hOm, hpos, -, hr, hbot, -⟩ := hbd
  obtain ⟨hbp, hps, ⟨c, Cp, hc, hpb⟩, hbe⟩ := hb
  obtain ⟨Ka, hKa, hba⟩ := exists_lvBd hOm hpos ha
  obtain ⟨Kb, hKb, hbb⟩ := exists_lvBd hOm hpos hbp
  obtain ⟨C', hC'⟩ : ∃ C', C' = C₂ + (C₁ + 1) / c := ⟨_, rfl⟩
  have hq : 0 ≤ (C₁ + 1) / c := by positivity
  have hC'0 : 0 ≤ C' := by linarith
  have hC'c : C₁ + 1 ≤ C' * c := by
    rw [hC', add_mul, div_mul_cancel₀ _ hc.ne']
    nlinarith
  have hA := abs_nonneg Cp
  have hA' := le_abs_self Cp
  have h1 := mul_nonneg hC'0 hKb
  have h2 := mul_nonneg hC'0 hA
  refine ⟨1 + C' + Ka + Kb + K₀ + C' * Kb + C₁ + C' * |Cp| + |Cp|, fun K hK θ g t hθ hθb hg hgb ht hpsh s hs => ?_⟩
  have hgZ : A.SmoothOn Zᶜ g := fun j => (hg j).mono fun y hy => ⟨hy.1, trivial⟩
  have hθ' := isPotentialAdd A _ _ hθ (isPotentialRsmul A C' _ hbp)
  have hb1 : LvBd A Om K (θ + b.rsmul C') := by
    refine LvBd.mono (K := K₀ + C' * Kb) (fun j y hy w => ?_) hpos (by linarith)
    rw [lv_add (twice_differentiable_of_potential hθ hy) ((twice_differentiable_of_potential hbp hy).rsmul _), lv_rsmul (twice_differentiable_of_potential hbp hy)]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg hC'0, add_mul, mul_assoc]
    exact add_le_add (hθb j y hy w) (mul_le_mul_of_nonneg_left (hbb j y hy w) hC'0)
  have hb2 : LvBd A Om K b := hbb.mono hpos (by linarith)
  have hb3 : LvBd A Om K a := hba.mono hpos (by linarith)
  have hsm : A.SmoothOn Zᶜ fun x => g x + C' * p x := fun j => (hgZ j).add (contDiffOn_const.mul (hps j))
  have hup : ∀ x, x ∉ Z → g x + C' * p x ≤ -(1 * Real.log (r x)) := fun x hx => by
    have := one_le_log hr hx
    have h3 := mul_le_mul_of_nonneg_left (hpb x hx).2 hC'0
    have h4 := mul_le_mul_of_nonneg_right hC'c (zero_le_one.trans this)
    have h5 := (abs_le.1 (hgb x hx)).2
    nlinarith
  have hl1 : ∀ j, ∀ y ∈ (A.chart j).target, (A.chart j).symm y ∉ Z → ∀ w,
      leviAt A (θ + b.rsmul C' + LocPot.ofFun fun x => g x + C' * p x) j y w =
        leviAt A θ j y w + leviAt A (LocPot.ofFun g) j y w + C' * leviAt A (b + LocPot.ofFun p) j y w := by
    intro j y hy hyZ w
    rw [lv_add (twice_differentiable_of_potential hθ' hy) (twice_differentiable_off_set hZ hsm hy hyZ), lv_add (twice_differentiable_of_potential hθ hy) ((twice_differentiable_of_potential hbp hy).rsmul _),
      lv_rsmul (twice_differentiable_of_potential hbp hy), lv_fun (twice_differentiable_off_set hZ hgZ hy hyZ) (twice_differentiable_off_set hZ hps hy hyZ),
      lv_add (twice_differentiable_of_potential hbp hy) (twice_differentiable_off_set hZ hps hy hyZ)]
    ring
  have h0 : A.Smooth fun _ => (0 : ℝ) := fun _ => contDiffOn_const
  have hl3 : ∀ j, ∀ y ∈ (A.chart j).target, ∀ w,
      leviAt A (a + LocPot.ofFun fun _ => 0) j y w = leviAt A a j y w := by
    intro j y hy w
    rw [lv_add (twice_differentiable_of_potential ha hy) (twice_differentiable_of_potential (isPotential_ofFun A _ h0) hy), lv_zero, add_zero]
  have L1 : ListForm A Z r Om K (θ + b.rsmul C' + LocPot.ofFun fun x => g x + C' * p x) := by
    refine ⟨_, _, rfl, hθ', (hb1.psh hOm hθ').1, (hb1.psh hOm hθ').2, hsm, fun x hx => ⟨?_, ?_⟩,
      Or.inr (toBot_of_le hr hbot one_pos hup), fun j y hy hyZ w => ?_⟩
    · have := zero_le_one.trans (one_le_log hr hx)
      have h3 := mul_le_mul_of_nonneg_left (hpb x hx).1 hC'0
      have h4 := mul_le_mul_of_nonneg_right (show C₁ + C' * Cp ≤ K by nlinarith) this
      have h5 := (abs_le.1 (hgb x hx)).1
      nlinarith
    · linarith [hup x hx, one_le_log hr hx]
    · have h3 := hpsh j y hy hyZ w
      have cb := (twice_differentiable_of_potential hbp hy).add (twice_differentiable_off_set hZ hps hy hyZ)
      rw [lv_add ((twice_differentiable_of_potential hθ hy).add (twice_differentiable_off_set hZ hgZ hy hyZ)) (cb.rsmul _), lv_rsmul cb,
        lv_add (twice_differentiable_of_potential hθ hy) (twice_differentiable_off_set hZ hgZ hy hyZ)] at h3
      rw [hl1 j y hy hyZ]
      have h4 := mul_le_mul_of_nonneg_right (show t ≤ C' by linarith) (hbe j y hy hyZ w)
      linarith
  have L2 : ListForm A Z r Om K (b + LocPot.ofFun p) := by
    refine ⟨_, _, rfl, hbp, (hb2.psh hOm hbp).1, (hb2.psh hOm hbp).2, hps, fun x hx => ⟨?_, ?_⟩,
      Or.inr (toBot_of_le hr hbot hc fun x hx => (hpb x hx).2), hbe⟩
    · have := zero_le_one.trans (one_le_log hr hx)
      have h4 := mul_le_mul_of_nonneg_right (show Cp ≤ K by linarith) this
      linarith [(hpb x hx).1]
    · have := mul_nonneg hc.le (zero_le_one.trans (one_le_log hr hx))
      linarith [(hpb x hx).2]
  have L3 : ListForm A Z r Om K (a + LocPot.ofFun fun _ => 0) := by
    refine ⟨_, _, rfl, ha, (hb3.psh hOm ha).1, (hb3.psh hOm ha).2, fun _ => contDiffOn_const, fun x hx => ⟨?_, le_rfl⟩,
      Or.inl h0, fun j y hy _ w => ?_⟩
    · have := mul_nonneg (show 0 ≤ K by linarith) (zero_le_one.trans (one_le_log hr hx))
      linarith
    · rw [hl3 j y hy]
      exact lv_nonneg hap hy w
  have hs' := isPotentialRsmul A s _ ha
  refine ⟨isPotentialAdd A _ _ (isPotentialAdd A _ _ hθ hs') (isPotential_ofFun A _ hg),
    ![θ + b.rsmul C' + LocPot.ofFun fun x => g x + C' * p x, b + LocPot.ofFun p, a + LocPot.ofFun fun _ => 0],
    ![1, -C', s], fun l => ?_, fun j y hy hyZ w => ?_⟩
  · fin_cases l
    · exact ⟨L1, by simp; linarith⟩
    · exact ⟨L2, by simp [abs_of_nonneg hC'0]; linarith⟩
    · exact ⟨L3, by simp [abs_of_nonneg hs.1]; linarith [hs.2]⟩
  · rw [Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    rw [hl1 j y hy hyZ, hl3 j y hy, lv_add ((twice_differentiable_of_potential hθ hy).add (twice_differentiable_of_potential hs' hy)) (twice_differentiable_off_set hZ hgZ hy hyZ),
      lv_add (twice_differentiable_of_potential hθ hy) (twice_differentiable_of_potential hs' hy), lv_rsmul (twice_differentiable_of_potential ha hy)]
    ring
end GlobalTheory.Mean4O.InterpFam
