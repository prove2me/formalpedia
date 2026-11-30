-- Prove2me | solution 1 for Formalism.MainNotions.SelectionLemmas.Pf.restMon_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T22:31:07.600437+00:00
-- url     : https://prove2.me/submissions/2105bec4-172a-4dca-ace4-42fe8fbb5a35

import Definitions.hex_9a.hex_fc.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_SumSingleApplyZero
import Definitions.hex_59.hex_06.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_OldestLetterInSegment
import Definitions.hex_a1.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_TauDegreeOnPathBound
import Theorems.hex_b0.hex_eb.Thm_Formalism_MainNotions_SelectionLemmas_Pf_beS_congr
import Theorems.hex_63.hex_d5.Thm_Formalism_MainNotions_SelectionLemmas_Pf_IsPATH_congr
import Theorems.hex_0e.hex_2b.Thm_Formalism_MainNotions_SelectionLemmas_Pf_IsGood_congr
import Theorems.hex_f5.hex_fc.Thm_Formalism_MainNotions_SelectionLemmas_Pf_restr_setTau_low
import Theorems.hex_cc.hex_3a.Thm_Formalism_MainNotions_SelectionLemmas_Pf_restr_setTau_tau
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_e9.hex_3c.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_segE_strictMono
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_00.hex_b1.Thm_Formalism_MainNotions_SelectionLemmas_Pf_k_r_le_segN
import Theorems.hex_06.hex_41.Thm_Formalism_MainNotions_SelectionLemmas_Pf_kfr_le
import Theorems.hex_14.hex_b9.Thm_Formalism_MainNotions_SelectionLemmas_Pf_segE_eq_fr_iff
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
noncomputable section
open MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.SelectionLemmas.Pf
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.G.Joints.StandardMonomialSpace
namespace Formalism.MainNotions.SelectionLemmas.Pf
theorem _root_.solution (C₀ : ℝ) (h61 : BetaRatioBound C₀) (h21 : TauDegreeOnPathBound) (h63 : ResidueClassCount) : RestMon C₀ := by
  intro p n' r K _ _ _ X hX hLa hk j b hA hfin ρ
  classical
  have hV := hX.valid
  have hr : 0 < r := NeZero.pos r
  have hY : (1 : ℝ) ≤ X.Y := hX.Y1
  have hrhs : (0 : ℝ) ≤ ∑ e ∈ Fintype.piFinset fun i : Fin r =>
      (Finset.range (r * X.Qc p K j)).filter fun e => e % X.Qc p K j = ρ i % X.Qc p K j,
        (Nat.card (X.Idx p K j (X.restr j (X.setTau j b e))) : ℝ) :=
    Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  rcases le_or_gt (1 - (r : ℝ) / (2 * X.Y)) 0 with hneg | hpos
  · rw [max_eq_left hneg, mul_zero, zero_pow hr.ne', mul_zero]
    exact hrhs
  rw [max_eq_right hpos.le]
  set be := X.beS p K j (X.restr j b) with hbe
  set Q := X.Qc p K j with hQ
  have hQpos : 0 < Q := by
    rw [hQ]; unfold Dat.Qc
    exact pow_pos hX.prime.pos _
  have hbeQ : 4 * X.Y * (be : ℝ) ≤ (Q : ℝ) := h61 p n' r K X hX hLa hk j b hA
  have hbeQ' : 4 * be ≤ Q := by
    have : (4 : ℝ) * (be : ℝ) ≤ (Q : ℝ) := by nlinarith [Nat.cast_nonneg (α := ℝ) be]
    exact_mod_cast this
  obtain ⟨T, hT⟩ : ∃ T, Q = T + 2 * be := ⟨Q - 2 * be, by omega⟩
  have hTpos : 0 < T := by omega
  have hrN := k_r_le_segN X.F hV hr j
  let idxT : Fin r → Fin (segN X.F j) := fun i' => ⟨segN X.F j - r + i'.val, by have := i'.isLt; omega⟩
  have hidx : ∀ i', segE X.F j (idxT i') = X.F.fr j i'.val := fun i' =>
    (segE_eq_fr_iff X.F hV j _ i'.isLt).mpr rfl
  have := Fintype.ofFinite (X.Tset p K j (X.restr j b))
  let ddOf : X.Tset p K j (X.restr j b) → Fin (segN X.F j) → ℕ := fun τ => Classical.choose τ.2
  have hdd : ∀ τ : X.Tset p K j (X.restr j b), X.IsPATH p K j (X.restr j b) τ.1.1 (ddOf τ) ∧
      X.IsGood p K j (X.restr j b) τ.1.1 ∧ IsSt (tanPart τ.1.1) τ.1.2 := fun τ => Classical.choose_spec τ.2
  let dtau : X.Tset p K j (X.restr j b) → Fin r → ℕ := fun τ i' => ddOf τ (idxT i')
  have hdtau : ∀ τ i', dtau τ i' ≤ 2 * be := by
    intro τ i'
    refine h21 p n' r K X hX j _ _ _ (hdd τ).1 (idxT i') ?_
    rw [hidx]
    exact kfr_le X.F hV j (Nat.zero_le _) i'.isLt
  let Wfin : Finset (Fin r → ℕ) := Fintype.piFinset fun _ : Fin r => Finset.range T
  let Ufin : Finset (Fin r × Fin r → ℕ) := Fintype.piFinset fun _ : Fin r × Fin r => Finset.range T
  let φ : X.Tset p K j (X.restr j b) × (Fin r × Fin r → ℕ) → Fin r → ℕ := fun x i' =>
    dtau x.1 i' + ∑ c, x.2 (i', c)
  let A : Finset (X.Tset p K j (X.restr j b) × (Fin r × Fin r → ℕ)) :=
    ((Finset.univ : Finset (X.Tset p K j (X.restr j b))) ×ˢ Ufin).filter fun x => ∀ i', φ x i' % Q = ρ i' % Q
  set E := Fintype.piFinset fun i : Fin r => (Finset.range (r * Q)).filter fun e => e % Q = ρ i % Q with hE
  set cst : ℝ := (Q : ℝ) ^ (r - 1) * (1 - (r : ℝ) / (2 * X.Y)) with hcst
  have hcst0 : 0 ≤ cst := by positivity

  have hφE : ∀ x ∈ A, φ x ∈ E := by
    intro x hx
    obtain ⟨hx1, hx2⟩ := Finset.mem_filter.mp hx
    have hu := (Finset.mem_product.mp hx1).2
    rw [Fintype.mem_piFinset] at hu
    rw [hE, Fintype.mem_piFinset]
    intro i'
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hx2 i'⟩
    have h1 : ∑ c, x.2 (i', c) ≤ r * (T - 1) := by
      have := Finset.sum_le_card_nsmul (Finset.univ : Finset (Fin r)) (fun c => x.2 (i', c)) (T - 1) (by
        intro c _
        have := Finset.mem_range.mp (hu (i', c))
        omega)
      simpa using this
    have h2 := hdtau x.1 i'
    have h3 : r * (T - 1) + r = r * T := by
      obtain ⟨T', rfl⟩ : ∃ T', T = T' + 1 := ⟨T - 1, by omega⟩
      simp only [Nat.add_sub_cancel]; ring
    have h4 : 2 * be ≤ r * (2 * be) := Nat.le_mul_of_pos_left _ hr
    have h5 : r * Q = r * T + r * (2 * be) := by rw [hT]; ring
    show dtau x.1 i' + ∑ c, x.2 (i', c) < r * Q
    omega

  have hfib : ∀ e ∈ E, (A.filter fun x => φ x = e).card ≤ Nat.card (X.Idx p K j (X.restr j (X.setTau j b e))) := by
    intro e _
    have hlow := restr_setTau_low X j b e
    have hbe' : X.beS p K j (X.restr j (X.setTau j b e)) = be := (beS_congr X p K j hlow).symm
    have hfinI : Finite (X.Idx p K j (X.restr j (X.setTau j b e))) := by
      let g : X.Idx p K j (X.restr j (X.setTau j b e)) →
          X.Tset p K j (X.restr j b) × (Fin r × Fin r → Fin Q) := fun q =>
        (⟨(q.1.1, q.1.2.1), by
          obtain ⟨dd, h1, h2, h3, -⟩ := q.2
          exact ⟨dd, IsPATH_congr X p K j (fun x hx => (hlow x hx).symm) h1,
            IsGood_congr X p K hX j (fun x hx => (hlow x hx).symm) h2, h3⟩⟩,
          fun v => ⟨q.1.2.2 v, by
            obtain ⟨dd, -, -, -, h4, -⟩ := q.2
            have := h4 v
            omega⟩)
      refine Finite.of_injective g ?_
      intro q q' hqq
      have h1 : q.1.1 = q'.1.1 := congrArg (fun z => z.1.1.1) hqq
      have h2 : q.1.2.1 = q'.1.2.1 := congrArg (fun z => z.1.1.2) hqq
      refine Subtype.ext (Prod.ext h1 (Prod.ext h2 ?_))
      funext v
      exact congrArg (fun z => (z.2 v).val) hqq
    let g : {x // x ∈ A.filter fun x => φ x = e} → X.Idx p K j (X.restr j (X.setTau j b e)) := fun x =>
      ⟨(x.1.1.1.1, x.1.1.1.2, x.1.2), by
        obtain ⟨hxA, hxe⟩ := Finset.mem_filter.mp x.2
        obtain ⟨hx1, hx2⟩ := Finset.mem_filter.mp hxA
        have hu := (Finset.mem_product.mp hx1).2
        rw [Fintype.mem_piFinset] at hu
        refine ⟨ddOf x.1.1, IsPATH_congr X p K j hlow (hdd x.1.1).1, IsGood_congr X p K hX j hlow (hdd x.1.1).2.1,
          (hdd x.1.1).2.2, ?_, ?_⟩
        · intro v
          rw [hbe']
          have := Finset.mem_range.mp (hu v)
          show x.1.2 v + 2 * be < Q
          omega
        · intro i i' hi
          have hii : i = idxT i' := (segE_strictMono X.F j).injective (hi.trans (hidx i').symm)
          rw [restr_setTau_tau X p K hX j b e i', hii]
          exact congrFun hxe i'⟩
    have hg : Function.Injective g := by
      intro x x' hxx
      have h1 : x.1.1.1.1 = x'.1.1.1.1 := congrArg (fun z => z.1.1) hxx
      have h2 : x.1.1.1.2 = x'.1.1.1.2 := congrArg (fun z => z.1.2.1) hxx
      have h3 : x.1.2 = x'.1.2 := congrArg (fun z => z.1.2.2) hxx
      exact Subtype.ext (Prod.ext (Subtype.ext (Prod.ext h1 h2)) h3)
    have := Nat.card_le_card_of_injective g hg
    rwa [Nat.card_eq_fintype_card, Fintype.card_coe] at this

  have hcount : ∀ τ : X.Tset p K j (X.restr j b), cst ^ r ≤ ((A.filter fun x => x.1 = τ).card : ℝ) := by
    intro τ
    have h1 : ∀ i' : Fin r, cst ≤ ((Wfin.filter fun w => (dtau τ i' + ∑ c, w c) % Q = ρ i' % Q).card : ℝ) := by
      intro i'
      have h63' := h63 r Q be (dtau τ i') (ρ i') hX.r2 (by omega)
      rw [show Q - 2 * be = T by omega] at h63'
      refine le_trans ?_ h63'
      rw [hcst]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hQr : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQpos
      have hYp : (0 : ℝ) < X.Y := by linarith
      have : 2 * (r : ℝ) * (be : ℝ) / Q ≤ (r : ℝ) / (2 * X.Y) := by
        rw [div_le_div_iff₀ hQr (by positivity)]
        have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg _
        nlinarith
      linarith
    have h2 : (Fintype.piFinset fun i' : Fin r =>
        Wfin.filter fun w => (dtau τ i' + ∑ c, w c) % Q = ρ i' % Q).card ≤ (A.filter fun x => x.1 = τ).card := by
      refine Finset.card_le_card_of_injOn (fun w => (τ, fun v : Fin r × Fin r => w v.1 v.2)) ?_ ?_
      · intro w hw
        have hw' := Fintype.mem_piFinset.mp (Finset.mem_coe.mp hw)
        refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_univ _, Fintype.mem_piFinset.mpr fun v => ?_⟩, fun i' => ?_⟩, rfl⟩)
        · exact Fintype.mem_piFinset.mp (Finset.mem_filter.mp (hw' v.1)).1 v.2
        · exact (Finset.mem_filter.mp (hw' i')).2
      · intro w _ w' _ hww
        simp only [Prod.mk.injEq, true_and] at hww
        funext a c
        exact congrFun hww (a, c)
    rw [Fintype.card_piFinset] at h2
    have h3 : cst ^ r ≤ ∏ i' : Fin r, ((Wfin.filter fun w => (dtau τ i' + ∑ c, w c) % Q = ρ i' % Q).card : ℝ) := by
      have : cst ^ r = ∏ _i' : Fin r, cst := by simp
      rw [this]
      exact Finset.prod_le_prod (fun _ _ => hcst0) fun i' _ => h1 i'
    refine le_trans h3 ?_
    exact_mod_cast h2
  have hA1 : A.card = ∑ τ : X.Tset p K j (X.restr j b), (A.filter fun x => x.1 = τ).card :=
    Finset.card_eq_sum_card_fiberwise fun x _ => Finset.mem_coe.mpr (Finset.mem_univ _)
  have hA2 : A.card = ∑ e ∈ E, (A.filter fun x => φ x = e).card :=
    Finset.card_eq_sum_card_fiberwise fun x hx => Finset.mem_coe.mpr (hφE x (Finset.mem_coe.mp hx))
  have hstep1 : (Nat.card (X.Tset p K j (X.restr j b)) : ℝ) * cst ^ r ≤ (A.card : ℝ) := by
    rw [hA1, Nat.card_eq_fintype_card]
    push_cast
    have : (Fintype.card (X.Tset p K j (X.restr j b)) : ℝ) * cst ^ r =
        ∑ _τ : X.Tset p K j (X.restr j b), cst ^ r := by
      simp
    rw [this]
    exact Finset.sum_le_sum fun τ _ => hcount τ
  refine le_trans hstep1 ?_
  rw [hA2]
  push_cast
  exact Finset.sum_le_sum fun e he => by exact_mod_cast hfib e he
end Formalism.MainNotions.SelectionLemmas.Pf
