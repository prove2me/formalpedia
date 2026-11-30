-- Prove2me | solution 1 for GlobalTheory.ShellMass.shellMass
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T05:28:17.548325+00:00
-- url     : https://prove2.me/submissions/86b6d571-4693-4f98-b439-ec6ae91be2d9

import Mathlib
import Definitions.hex_ad.hex_55.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ProjectiveLineFubiniStudyFacts
import Definitions.hex_7f.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FirstChernLeviEqConstant
import Definitions.hex_9f.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedIntegralBoundScaledPotentialsStatement
import Definitions.hex_ce.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PshExtensionOffClosedSetStatement
import Definitions.hex_4f.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedIntegralCutoffLogDecay
import Theorems.hex_29.hex_fe.Thm_GlobalTheory_ShellMass_smoothOn_contDiffAt
import Theorems.hex_03.hex_30.Thm_GlobalTheory_ShellMass_leviAt_add_ofFun
import Theorems.hex_08.hex_df.Thm_GlobalTheory_ShellMass_leviAt_add
import Theorems.hex_c6.hex_9e.Thm_GlobalTheory_ShellMass_leviAt_rsmul
import Theorems.hex_ff.hex_26.Thm_GlobalTheory_ShellMass_leviAt_nonneg
import Theorems.hex_8f.hex_fd.Thm_GlobalTheory_ShellMass_isPsh_of_isPosPot
import Theorems.hex_e6.hex_0b.Thm_GlobalTheory_ShellMass_levi_sub_const
import Theorems.hex_20.hex_a8.Thm_GlobalTheory_ShellMass_maDens_mono_pt
import Theorems.hex_cd.hex_23.Thm_GlobalTheory_ShellMass_maMeasure_mono_on
import Theorems.hex_8b.hex_bc.Thm_GlobalTheory_ShellMass_trunc
import Theorems.hex_b4.hex_56.Thm_GlobalTheory_ShellMass_isOpen_sub
import Theorems.hex_6d.hex_dc.Thm_GlobalTheory_ShellMass_iUnion_sub
import Theorems.hex_02.hex_31.Thm_GlobalTheory_ShellMass_monotone_sub
import Theorems.hex_bd.hex_4a.Thm_GlobalTheory_ShellMass_mass_univ
import Theorems.hex_27.hex_de.Thm_GlobalTheory_ShellMass_cheb
import Theorems.hex_16.hex_50.Thm_GlobalTheory_ShellMass_locDens_contOn
import Theorems.hex_9c.hex_60.Thm_GlobalTheory_ShellMass_mInt_ind_le
import Theorems.hex_95.hex_ec.Thm_GlobalTheory_ShellMass_mIntegrable_ind
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_ff.hex_38.Thm_ReciprocityTheory_AnForm_M_isPotentialAdd
import Theorems.hex_37.hex_76.Thm_ReciprocityTheory_AnForm_M_isPotentialRsmul
import Theorems.hex_e5.hex_2a.Thm_ReciprocityTheory_AnForm_M_isPotential_ofFun
import Theorems.hex_67.hex_b3.Thm_ReciprocityTheory_AnForm_M_isPshRsmul
import Theorems.hex_22.hex_e1.Thm_ReciprocityTheory_AnForm_M_mIntNonneg
import Theorems.hex_1c.hex_32.Thm_ReciprocityTheory_AnForm_M_massIndep
import Theorems.hex_27.hex_68.Thm_ReciprocityTheory_AnForm_M_potSmoothAt
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_05.hex_8a.Thm_ReciprocityTheory_AnForm_levi_congr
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
open MeasureTheory
open scoped ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.ShellMass
namespace GlobalTheory.ShellMass
theorem _root_.solution : ∀ (e : ℕ) (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X] (A : FinHolAtlas e X) (Z : Set X) (r : X → ℝ) (Om : LocPot X), IsBd A Z r Om → ∀ K : ℝ, 1 ≤ K → ∃ C : ℝ, ∀ T : Fin e → LocPot X, (∀ i, ListForm A Z r Om K (T i)) → MIntegrable A T (cut Z Set.univ fun _ => 1) ∧ mInt A T (cut Z Set.univ fun _ => 1) ≤ C ∧ ∀ R : ℝ, Real.exp 1 ≤ R → mInt A T (cut Z {x | R ≤ r x} fun _ => 1) ≤ C * Real.log R ^ e / R := by
  intro e X _ _ _ A Z r Om hB K hK
  borelize X
  obtain ⟨C, hC0, hC⟩ := cheb hB hK
  obtain ⟨hZ, hZ0, hO, hOpos, hr, hre, hb, hri, -⟩ := hB
  have hOp := isPsh_of_isPosPot hOpos
  have hO' : IsPotential A (Om.rsmul K) := isPotentialRsmul A K Om hO
  have hOp' : IsPsh A (Om.rsmul K) := isPshRsmul A K Om (by linarith) hO hOp
  set V := mInt A (fun _ => Om.rsmul K) fun _ => 1 with hV
  have hV0 : 0 ≤ V := mIntNonneg A _ (fun _ => hO') (fun _ => hOp') _ fun _ => zero_le_one
  refine ⟨max V (C * (K + 2) ^ e), fun T hT => ?_⟩
  choose θ u hTe hθ hθ1 hθ2 hu hub hc hps using hT
  obtain rfl : T = fun i => θ i + LocPot.ofFun (u i) := funext hTe
  set T : Fin e → LocPot X := fun i => θ i + LocPot.ofFun (u i) with hTd
  have hlog : ∀ R, Real.exp 1 ≤ R → 1 ≤ Real.log R := fun R hR =>
    (Real.le_log_iff_exp_le ((Real.exp_pos 1).trans_le hR)).2 hR
  have hud : ∀ i j, ∀ y ∈ (A.chart j).target, (A.chart j).symm y ∉ Z →
      ContDiffAt ℝ 2 (u i ∘ (A.chart j).symm) y := fun i j y hy hn =>
    smoothOn_contDiffAt hZ.isOpen_compl (hu i) j hy hn
  have hTS : ∀ i j, ∀ y ∈ (A.chart j).target, (A.chart j).symm y ∉ Z → ∀ w,
      leviAt A (T i) j y w ≤ leviAt A (Om.rsmul K) j y w + levi (u i ∘ (A.chart j).symm) y w := by
    intro i j y hy hn w
    have a1 := leviAt_nonneg (hθ2 i) j hy w
    rw [leviAt_add hO' (isPotentialRsmul A _ _ (hθ i)) j hy, leviAt_rsmul (θ i)] at a1
    simp only [hTd]
    rw [leviAt_add_ofFun (hθ i) j hy (hud i j y hy hn)]
    linarith
  have htr : ∀ R, Real.exp 1 ≤ R → ∀ i, ∃ v : X → ℝ, (A.Smooth v ∧
      (∀ x, -(K * Real.log R + 2) ≤ v x ∧ v x ≤ 0) ∧ IsPsh A (Om.rsmul K + LocPot.ofFun v)) ∧
      ∀ j, ∀ y ∈ (A.chart j).target, (A.chart j).symm y ∈ {x | x ∉ Z ∧ r x < R} → ∀ w,
        leviAt A (Om.rsmul K + LocPot.ofFun v) j y w =
          leviAt A (Om.rsmul K) j y w + levi (u i ∘ (A.chart j).symm) y w := by
    intro R hR i
    obtain ⟨v, η, h1, h2, h3, -, -, h6, -⟩ := trunc (M := K * Real.log R + 2) (u := u i)
      (by nlinarith [hlog R hR]) hZ hZ0 hO' hOp' (hu i) (fun x hx => (hub i x hx).2)
      (fun j y hy hn w => (hps i j y hy hn w).trans (hTS i j y hy hn w)) (hc i)
    refine ⟨v, ⟨h1, h3, h2⟩, fun j y hy hn w => ?_⟩
    rw [leviAt_add_ofFun hO' j hy (smoothOn_contDiffAt isOpen_univ h1 j hy trivial),
      ← levi_sub_const (u i ∘ (A.chart j).symm) η]
    congr 1
    apply levi_congr
    filter_upwards [((A.chart j).isOpen_inter_preimage_symm (isOpen_sub hZ hr R)).mem_nhds ⟨hy, hn⟩]
      with z hz
    refine h6 _ hz.2.1 ?_
    have a1 := (hub i _ hz.2.1).1
    have a2 : Real.log (r ((A.chart j).symm z)) ≤ Real.log R :=
      Real.log_le_log ((Real.exp_pos 1).trans_le (hre _ hz.2.1)) hz.2.2.le
    nlinarith
  choose! v hv hvl using htr
  set Ψ : ℝ → Fin e → LocPot X := fun R i => Om.rsmul K + LocPot.ofFun (v R i) with hΨ
  have hΨ1 : ∀ R, Real.exp 1 ≤ R → ∀ i, IsPotential A (Ψ R i) := fun R hR i =>
    isPotentialAdd A _ _ hO' (isPotential_ofFun A _ (hv R hR i).1)
  have hΨ2 : ∀ R, Real.exp 1 ≤ R → ∀ i, IsPsh A (Ψ R i) := fun R hR i => (hv R hR i).2.2
  have hΨV : ∀ R, Real.exp 1 ≤ R → mInt A (Ψ R) (fun _ => 1) = V := fun R hR =>
    massIndep A _ (v R) (fun _ => hO') fun i => (hv R hR i).1
  have hΨm : ∀ R, Real.exp 1 ≤ R → maMeasure A (Ψ R) Set.univ = ENNReal.ofReal V := fun R hR => by
    rw [mass_univ _ (hΨ1 R hR) (hΨ2 R hR), hΨV R hR]
  have hTd2 : ∀ i j, ∀ y ∈ (A.chart j).target, (A.chart j).symm y ∉ Z →
      ContDiffAt ℝ 2 ((T i).φ ((A.chart j).symm y) ∘ (A.chart j).symm) y := fun i j y hy hn =>
    (potSmoothAt A _ (hθ i) _ j ⟨hy, (θ i).mem_U _⟩).add (hud i j y hy hn)
  have hΨd : ∀ R, Real.exp 1 ≤ R → ∀ i j, ∀ y ∈ (A.chart j).target,
      ContDiffAt ℝ 2 ((Ψ R i).φ ((A.chart j).symm y) ∘ (A.chart j).symm) y := fun R hR i j y hy =>
    potSmoothAt A _ (hΨ1 R hR i) _ j ⟨hy, (Ψ R i).mem_U _⟩
  have hT0 : ∀ j, ∀ y ∈ (A.chart j).target, (A.chart j).symm y ∈ Zᶜ → 0 ≤ locDens A T j y :=
    fun j y hy hn => (maDens_mono_pt _ _ y (fun i => hTd2 i j y hy hn) (fun i => hTd2 i j y hy hn)
      (fun i w => hps i j y hy hn w) fun i w => le_rfl).1
  have hTΨ : ∀ R, Real.exp 1 ≤ R → ∀ j, ∀ y ∈ (A.chart j).target,
      (A.chart j).symm y ∈ {x | x ∉ Z ∧ r x < R} → locDens A T j y ≤ locDens A (Ψ R) j y :=
    fun R hR j y hy hn => (maDens_mono_pt _ _ y (fun i => hTd2 i j y hy hn.1) (fun i => hΨd R hR i j y hy)
      (fun i w => hps i j y hy hn.1 w) fun i w =>
        (hTS i j y hy hn.1 w).trans (hvl R hR i j y hy hn w).ge).2
  have hΨΨ : ∀ R R', Real.exp 1 ≤ R → R ≤ R' → ∀ j, ∀ y ∈ (A.chart j).target,
      (A.chart j).symm y ∈ {x | x ∉ Z ∧ r x < R} → locDens A (Ψ R) j y ≤ locDens A (Ψ R') j y :=
    fun R R' hR h j y hy hn => (maDens_mono_pt _ _ y (fun i => hΨd R hR i j y hy)
      (fun i => hΨd R' (hR.trans h) i j y hy) (fun i w => leviAt_nonneg (hΨ2 R hR i) j hy w) fun i w =>
        (hvl R hR i j y hy hn w).le.trans (hvl R' (hR.trans h) i j y hy ⟨hn.1, hn.2.trans_le h⟩ w).ge).2
  have hTc := locDens_contOn hZ hθ hu hps
  have hn : ∀ (R : ℝ) (n : ℕ), R ≤ R + n := fun R n => le_add_of_nonneg_right n.cast_nonneg
  have hcut : cut Z Set.univ (fun _ => (1 : ℝ)) = Zᶜ.indicator fun _ => 1 := by
    unfold cut
    rw [Set.univ_inter]
  refine ⟨?_, ?_, fun R hR => ?_⟩
  · rw [hcut]
    exact mIntegrable_ind hZ.isOpen_compl hTc hT0 _ (fun n => isOpen_sub hZ hr _)
      (monotone_sub Z r (Real.exp 1)) (iUnion_sub Z r _) (fun n => Ψ (Real.exp 1 + n))
      (fun n => hΨ1 _ (hn _ n)) (fun n => hΨ2 _ (hn _ n)) (fun n => hTΨ _ (hn _ n))
      fun n => (hΨV _ (hn _ n)).le
  · rw [hcut]
    refine (mInt_ind_le hZ.isOpen_compl hZ.isOpen_compl.measurableSet le_rfl hTc hT0 hV0 ?_).trans
      (le_max_left _ _)
    rw [← iUnion_sub Z r (Real.exp 1), (monotone_sub Z r _).measure_iUnion]
    refine iSup_le fun n => ?_
    exact (maMeasure_mono_on T _ (isOpen_sub hZ hr _).measurableSet (hTΨ _ (hn _ n))).trans
      ((measure_mono (Set.subset_univ _)).trans (hΨm _ (hn _ n)).le)
  · have hR0 : 0 < R := (Real.exp_pos 1).trans_le hR
    have hE : {x | R ≤ r x} ∩ Zᶜ = ⋃ n : ℕ, ({x | x ∉ Z ∧ r x < R + n} \ {x | x ∉ Z ∧ r x < R}) := by
      rw [← Set.iUnion_diff, iUnion_sub]
      ext x
      simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_compl_iff, Set.mem_diff, not_and, not_lt]
      tauto
    have hm : ∀ n : ℕ, MeasurableSet ({x | x ∉ Z ∧ r x < R + n} \ {x | x ∉ Z ∧ r x < R}) := fun n =>
      (isOpen_sub hZ hr _).measurableSet.diff (isOpen_sub hZ hr _).measurableSet
    have hmR := (isOpen_sub hZ hr R).measurableSet
    have hl := hlog R hR
    have hM : 1 ≤ K * Real.log R + 2 := by nlinarith
    unfold cut
    refine (mInt_ind_le (C := C * (K * Real.log R + 2) ^ e / R) hZ.isOpen_compl
      (hE ▸ MeasurableSet.iUnion hm) Set.inter_subset_right hTc hT0 (by positivity) ?_).trans ?_
    · rw [hE, Monotone.measure_iUnion fun n m h => Set.diff_subset_diff_left (monotone_sub Z r R h)]
      refine iSup_le fun n => ?_
      refine (maMeasure_mono_on T (Ψ (R + n)) (hm n)
        fun j y hy h => hTΨ _ (hR.trans (hn R n)) j y hy h.1).trans ?_
      refine le_trans ?_ (hC (v R) _ R hM hR0 (hv R hR))
      have e1 := measure_add_measure_compl (μ := maMeasure A (Ψ R)) hmR
      have e2 := measure_add_measure_compl (μ := maMeasure A (Ψ (R + n))) hmR
      rw [hΨm R hR] at e1
      rw [hΨm _ (hR.trans (hn R n))] at e2
      have e3 := maMeasure_mono_on (Ψ R) (Ψ (R + n)) hmR (hΨΨ R _ hR (hn R n))
      have e4 : maMeasure A (Ψ R) {x | x ∉ Z ∧ r x < R} ≠ ⊤ :=
        ne_top_of_le_ne_top ENNReal.ofReal_ne_top (e1 ▸ le_self_add)
      refine (measure_mono (Set.diff_subset_compl _ _)).trans ?_
      refine (ENNReal.add_le_add_iff_left e4).1 ?_
      rw [e1, ← e2]
      gcongr
    · refine div_le_div_of_nonneg_right ?_ hR0.le
      calc C * (K * Real.log R + 2) ^ e ≤ C * ((K + 2) * Real.log R) ^ e := by
            gcongr
            nlinarith
        _ = C * (K + 2) ^ e * Real.log R ^ e := by rw [mul_pow, mul_assoc]
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
end GlobalTheory.ShellMass
