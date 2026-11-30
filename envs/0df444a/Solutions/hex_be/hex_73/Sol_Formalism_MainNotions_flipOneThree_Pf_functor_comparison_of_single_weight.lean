-- Prove2me | solution 1 for Formalism.MainNotions.flipOneThree.Pf.functor_comparison_of_single_weight
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T22:34:42.682966+00:00
-- url     : https://prove2.me/submissions/c749bd52-63e6-4854-9e62-77a6e755f68c

import Definitions.hex_32.hex_08.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_ProdSmulPowT
import Definitions.hex_39.hex_00.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_SingleWeightLatticeComparison
import Definitions.hex_c0.hex_ce.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_OneMemDualWeyl
import Definitions.hex_3b.hex_08.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_FactorizationBoundMonoLattices
import Definitions.hex_62.hex_9f.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_FunctorComparisonOfSingleWeight
import Theorems.hex_22.hex_88.Thm_Formalism_MainNotions_flipOneThree_Pf_ex_val
import Theorems.hex_70.hex_ec.Thm_Formalism_MainNotions_flipOneThree_Pf_lamAt_flat_top
import Theorems.hex_03.hex_9e.Thm_Formalism_MainNotions_flipOneThree_Pf_lamAt_flat_off
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_39.hex_03.Thm_Formalism_GradedWeylDivisibility_one_mem_dualWeyl
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_fa.hex_7e.Thm_Formalism_MainNotions_flipOneThree_Pf_Vsp_eq
import Theorems.hex_78.hex_e3.Thm_Formalism_MainNotions_flipOneThree_Pf_flattened_weight_dominant
import Theorems.hex_83.hex_1e.Thm_Formalism_MainNotions_flipOneThree_Pf_genRegroupT
import Theorems.hex_5e.hex_f8.Thm_Formalism_MainNotions_flipOneThree_Pf_invariant_sections_zero_weight_iff
import Theorems.hex_e7.hex_47.Thm_Formalism_MainNotions_flipOneThree_Pf_ioMem
import Theorems.hex_aa.hex_00.Thm_Formalism_MainNotions_flipOneThree_Pf_nuOf_zero
import Theorems.hex_3a.hex_9f.Thm_Formalism_MainNotions_flipOneThree_Pf_one_mem_dualWeyl
import Theorems.hex_9f.hex_6f.Thm_Formalism_MainNotions_flipOneThree_Pf_prMem
import Theorems.hex_a6.hex_0e.Thm_Formalism_MainNotions_flipOneThree_Pf_prodTopsT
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
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.GradedWeylDivisibility MvPolynomial
namespace Formalism.MainNotions.flipOneThree.Pf
theorem _root_.solution (hIOe : ExistsIO) (hPRe : ExistsPR) (hK2 : RegroupP) (h : SingleWeightLatticeComparison) : LatticeFunctorComparison := by
  classical
  intro p n' R m hm TT a A B hdeg
  let Ps : TT → ℕ := fun s => if Even s.val.val then A s else B s
  let Qs : TT → ℕ := fun s => if Even s.val.val then B s else A s
  have hdeg' : ∀ s, Ps s + Qs s + 1 ≤ 8 * a := fun s => by
    have := hdeg s
    simp only [Ps, Qs]
    split_ifs <;> omega
  have hmin : ∀ s, min (Ps s) (Qs s) = min (A s) (B s) := fun s => by
    simp only [Ps, Qs]
    split_ifs
    · rfl
    · exact min_comm _ _
  choose i1 pr1 hsum1 hrange1 hlat1 using fun s : TT => h p n' R m hm a (Ps s) (Qs s) (hdeg' s)
  choose IO hIO using fun j : TT → ℕ =>
    hIOe R.Kf (Fin n') (Fin (m + 1) × Fin (m + 1)) TT (fun s => i1 s (j s))
  choose PR hPR using fun j : TT → ℕ =>
    hPRe R.Kf (Fin n') (Fin (m + 1) × Fin (m + 1)) TT (fun s => pr1 s (j s))
  set Jf := Fintype.piFinset (fun s : TT => Finset.range (min (A s) (B s) + 1)) with hJf
  let lamj : (TT → ℕ) → Fin n' → Fin (m + 1) → ℤ := fun j => flatW m (fun s => A s - j s) (fun s => B s - j s)
  have hjle : ∀ j ∈ Jf, ∀ s, j s ≤ min (Ps s) (Qs s) := fun j hj s => by
    rw [hmin]
    exact Nat.lt_succ_iff.1 (Finset.mem_range.1 ((Fintype.mem_piFinset.1 hj) s))
  have hwt : ∀ (j : TT → ℕ) (s : TT), lamAt (lamj j) s.val = wtPQ m (Ps s - j s) (Qs s - j s) := fun j s => by
    rw [lamAt_flat_top m (by omega)]
    simp only [Ps, Qs]
    split_ifs <;> rfl
  have hoff : ∀ (j : TT → ℕ) (s : Fin n'), s ∉ TT → lamAt (lamj j) s = 0 := fun j s hs => lamAt_flat_off m _ _ s hs
  have hhh : ∀ (s : TT) (b : Bool), hhWt m TT (ex A) (ex B) (s, b) = letterWt m (if b then Ps s else Qs s) b := by
    intro s b
    unfold hhWt hhDeg
    cases b <;> simp [ex_val, Ps, Qs]
  have hdom : ∀ j, IsDominant (lamj j) := fun j => flattened_weight_dominant m _ _

  have hVHH : VHH (m := m) R.Kf TT (ex A) (ex B) = tensorLat R.Kf R.Kf
      (fun x : TT × Bool => dualWeyl R.Kf (m + 1) (m + 1) (nuOf (hhWt m TT (ex A) (ex B) x))) := rfl
  have htwoSp : ∀ s : TT, tensorLat R.Kf R.Kf
      (fun b : Bool => dualWeyl R.Kf (m + 1) (m + 1) (nuOf (hhWt m TT (ex A) (ex B) (s, b)))) =
      twoSp R.Kf m (Ps s) (Qs s) := fun s => by
    unfold twoSp
    congr 1
    funext b
    rw [hhh]
  have hioV : ∀ j ∈ Jf, ∀ y ∈ Vsp R.Kf (lamj j), IO j y ∈ VHH (m := m) R.Kf TT (ex A) (ex B) := by
    intro j hj y hy
    rw [Vsp_eq R.Kf _ (hdom j)] at hy
    have := ioMem (A := R.Kf) TT hK2 (fun s => i1 s (j s)) (IO j) (hIO j) _
      (fun x : TT × Bool => dualWeyl R.Kf (m + 1) (m + 1) (nuOf (hhWt m TT (ex A) (ex B) x))) 1
      (fun s y hy => by
        rw [one_smul, htwoSp]
        rw [hwt] at hy
        exact ((hrange1 s (j s) (hjle j hj s)).2 y hy))
      (fun s hs y hy => by
        rw [hoff j s hs, nuOf_zero] at hy
        exact ⟨_, tn_const _ _ y hy⟩) y hy
    rw [one_pow, one_smul] at this
    exact this
  have hprV : ∀ j ∈ Jf, ∀ x ∈ VHH (m := m) R.Kf TT (ex A) (ex B), PR j x ∈ Vsp R.Kf (lamj j) := by
    intro j hj x hx
    rw [Vsp_eq R.Kf _ (hdom j)]
    have := prMem (A := R.Kf) TT (fun s => pr1 s (j s)) (PR j) (hPR j)
      (fun s => dualWeyl R.Kf (m + 1) (m + 1) (nuOf (lamAt (lamj j) s)))
      (fun x : TT × Bool => dualWeyl R.Kf (m + 1) (m + 1) (nuOf (hhWt m TT (ex A) (ex B) x))) 1
      (fun s x hx => by
        rw [one_smul, hwt]
        rw [htwoSp] at hx
        exact ((hrange1 s (j s) (hjle j hj s)).1 x hx))
      (fun s hs => by
        rw [hoff j s hs, nuOf_zero]
        exact one_mem_dualWeyl _ _ _) x hx
    rw [one_pow, one_smul] at this
    exact this

  have hsumA : ∀ x ∈ VHH (m := m) R.Kf TT (ex A) (ex B), ∑ j ∈ Jf, IO j (PR j x) = x := by
    intro x hx
    rw [hVHH] at hx
    refine Submodule.span_induction (p := fun x _ => ∑ j ∈ Jf, IO j (PR j x) = x) ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨F, hF, rfl⟩
      rw [genRegroupT]
      set Y : TT → MvPolynomial (Bool × (Fin (m + 1) × Fin (m + 1))) R.Kf :=
        fun s => ∏ b, blockEmb R.Kf b (F (s, b)) with hY
      have hYm : ∀ s, Y s ∈ twoSp R.Kf m (Ps s) (Qs s) := fun s => by
        rw [← htwoSp]
        exact Submodule.subset_span ⟨fun b => F (s, b), fun b => hF _, rfl⟩
      have e1 : ∀ j, IO j (PR j (∏ s : TT, rename (fun v : Bool × (Fin (m + 1) × Fin (m + 1)) => ((s, v.1), v.2)) (Y s))) =
          ∏ s : TT, rename (fun v : Bool × (Fin (m + 1) × Fin (m + 1)) => ((s, v.1), v.2))
            (i1 s (j s) (pr1 s (j s) (Y s))) := by
        intro j
        rw [hPR j, prodTopsT TT (fun s => pr1 s (j s) (Y s))]
        have := hIO j (fun s => if h : s ∈ TT then pr1 ⟨s, h⟩ (j ⟨s, h⟩) (Y ⟨s, h⟩) else 1)
          (fun s hs => by rw [dif_neg hs])
        rw [show (∏ s : Fin n', blockEmb R.Kf s (if h : s ∈ TT then pr1 ⟨s, h⟩ (j ⟨s, h⟩) (Y ⟨s, h⟩) else 1)) =
          ∏ s : Fin n', rename (fun v => (s, v)) (if h : s ∈ TT then pr1 ⟨s, h⟩ (j ⟨s, h⟩) (Y ⟨s, h⟩) else 1) from rfl,
          this]
        refine Finset.prod_congr rfl fun s _ => ?_
        rw [dif_pos s.2]
      show ∑ j ∈ Jf, IO j (PR j (∏ s : TT, rename (fun v : Bool × (Fin (m + 1) × Fin (m + 1)) => ((s, v.1), v.2)) (Y s))) =
        ∏ s : TT, rename (fun v : Bool × (Fin (m + 1) × Fin (m + 1)) => ((s, v.1), v.2)) (Y s)
      simp only [e1]
      rw [hJf, ← Finset.prod_univ_sum (fun s : TT => Finset.range (min (A s) (B s) + 1))
        (fun s j => rename (fun v : Bool × (Fin (m + 1) × Fin (m + 1)) => ((s, v.1), v.2)) (i1 s j (pr1 s j (Y s))))]
      refine Finset.prod_congr rfl fun s _ => ?_
      rw [← map_sum, ← hmin s, hsum1 s (Y s) (hYm s)]
    · simp
    · intro x y _ _ hx hy
      simp only [map_add, Finset.sum_add_distrib, hx, hy]
    · intro c x _ hx
      simp only [map_smul]
      rw [← Finset.smul_sum, hx]
  refine ⟨fun j => if hj : j ∈ Jf then
      LinearMap.codRestrict _ ((IO j).comp (Submodule.subtype _)) (fun y => hioV j hj y.1 y.2) else 0,
    fun j => if hj : j ∈ Jf then
      LinearMap.codRestrict _ ((PR j).comp (Submodule.subtype _)) (fun x => hprV j hj x.1 x.2) else 0, ?_, ?_⟩
  · intro x
    apply Subtype.ext
    rw [← hsumA x.1 x.2]
    rw [Submodule.coe_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    simp only [dif_pos hj]
    rfl
  · intro M hM j hj
    simp only [dif_pos hj]
    have hpow : (p : R.Kf) ^ (TT.card * ⌈((m : ℝ) + 2) * lgA p a m⌉₊) =
        ((p : R.Kf) ^ ⌈((m : ℝ) + 2) * lgA p a m⌉₊) ^ TT.card := by rw [← pow_mul, mul_comm]
    have htwoLat : ∀ s : TT, tensorLat R.O R.Kf
        (fun b : Bool => H0 R.O m (hhWt m TT (ex A) (ex B) (s, b)) (M s.val)) =
        twoLat R.O m (Ps s) (Qs s) (M s.val) := fun s => by
      unfold twoLat
      congr 1
      funext b
      rw [hhh]
    constructor
    · intro x hx
      have := prMem (A := R.O) TT (fun s => pr1 s (j s)) (PR j) (hPR j)
        (fun s => H0 R.O m (lamAt (lamj j) s) (M s))
        (fun x : TT × Bool => H0 R.O m (hhWt m TT (ex A) (ex B) x) (M x.1.val))
        ((p : R.Kf) ^ ⌈((m : ℝ) + 2) * lgA p a m⌉₊)
        (fun s x hx => by
          rw [hwt]
          rw [htwoLat] at hx
          exact ((hlat1 s (M s.val) (hM _) (j s) (hjle j hj s)).1 x hx))
        (fun s hs => by
          rw [hoff j s hs]
          exact (invariant_sections_zero_weight_iff m (M s) (hM s) 1).2 ⟨1, by simp⟩) x.1 hx
      rw [← hpow] at this
      exact this
    · intro y hy
      have := ioMem (A := R.O) TT hK2 (fun s => i1 s (j s)) (IO j) (hIO j)
        (fun s => H0 R.O m (lamAt (lamj j) s) (M s))
        (fun x : TT × Bool => H0 R.O m (hhWt m TT (ex A) (ex B) x) (M x.1.val))
        ((p : R.Kf) ^ ⌈((m : ℝ) + 2) * lgA p a m⌉₊)
        (fun s y hy => by
          rw [htwoLat]
          rw [hwt] at hy
          exact ((hlat1 s (M s.val) (hM _) (j s) (hjle j hj s)).2 y hy))
        (fun s hs y hy => by
          rw [hoff j s hs] at hy
          exact (invariant_sections_zero_weight_iff m (M s) (hM s) y).1 hy) y.1 hy
      rw [← hpow] at this
      exact this
end Formalism.MainNotions.flipOneThree.Pf
