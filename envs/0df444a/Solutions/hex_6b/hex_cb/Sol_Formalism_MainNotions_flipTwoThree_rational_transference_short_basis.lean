-- Prove2me | solution 1 for Formalism.MainNotions.flipTwoThree.rational_transference_short_basis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T10:52:14.729936+00:00
-- url     : https://prove2.me/submissions/099c3660-75c5-49a5-911b-2752020e87f6

import Definitions.hex_f2.hex_29.Def_Formalism_SharpRestriction_GlobalSchurBounds_SlopeMaxOpenOfHookTwoLeV
import Definitions.hex_c4.hex_da.Def_Formalism_LocalRingCardinality_PosOfIsomEmb
import Definitions.hex_fa.hex_54.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_TransferenceMinima
import Definitions.hex_d6.hex_1d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_UpperSlopeOfMaximalConstant
import Definitions.hex_57.hex_f7.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PShortFrame
import Definitions.hex_f2.hex_0b.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PCoord
import Definitions.hex_c8.hex_d0.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_BranchingIntegralNormalised
import Definitions.hex_e4.hex_54.Def_Formalism_LocalToGlobal_GlobalTheory_HLatOpsP
import Definitions.hex_d3.hex_3e.Def_Formalism_SharpRestriction_GlobalSchurBounds_TotallyPositiveTraceGeOfNormDiscr
import Theorems.hex_37.hex_8b.Thm_Formalism_MainNotions_flipTwoThree_posSemidef_eq_transpose_mul
import Theorems.hex_84.hex_83.Thm_Formalism_MainNotions_flipTwoThree_exists_gap_above_finite_set
import Theorems.hex_43.hex_90.Thm_Formalism_MainNotions_flipTwoThree_bilinear_sum_smul_expand
import Theorems.hex_b0.hex_da.Thm_Formalism_FrobeniusOrbits_Principal_sum_comm
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on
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
open Formalism Formalism.MainNotions Formalism.MainNotions.flipTwoThree
open Module
open scoped InnerProductSpace Matrix
variable {V : Type*} [AddCommGroup V] [Module ℚ V] {d : ℕ}
namespace Formalism.MainNotions.flipTwoThree
theorem _root_.solution (hT : PI.TransferenceMinima) (hd : 0 < d)
    (B : V →ₗ[ℚ] V →ₗ[ℚ] ℚ) (hsymm : ∀ x y, B x y = B y x) (hpos : ∀ x, x ≠ 0 → 0 < B x x)
    (b : Basis (Fin d) ℚ V) (κ : ℝ) (hκ : 0 < κ)
    (hdual : ∀ x : V, x ≠ 0 → (∀ i, ∃ z : ℤ, B x (b i) = z) → κ ^ 2 ≤ ((B x x : ℚ) : ℝ)) :
    ∃ y : Fin d → V, (∀ j, y j ∈ Submodule.span ℤ (Set.range b)) ∧ LinearIndependent ℚ y ∧
      ∀ j, ((B (y j) (y j) : ℚ) : ℝ) ≤ (d : ℝ) ^ 2 / κ ^ 2 := by
  classical
  set Gq : Matrix (Fin d) (Fin d) ℚ := Matrix.of fun i j => B (b i) (b j) with hGq
  set G : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i j => ((B (b i) (b j) : ℚ) : ℝ) with hG
  have hquad : ∀ c : Fin d → ℚ, c ⬝ᵥ (Gq *ᵥ c) = B (∑ i, c i • b i) (∑ i, c i • b i) := by
    intro c
    rw [bilinear_sum_smul_expand]
    simp only [dotProduct, Matrix.mulVec, hGq, Matrix.of_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hnn : ∀ x, 0 ≤ B x x := by
    intro x
    by_cases hx : x = 0
    · rw [hx]; simp
    · exact (hpos x hx).le
  have hdetq : Gq.det ≠ 0 := by
    intro h0
    obtain ⟨c, hc, hc0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    have h1 := hquad c
    rw [hc0, dotProduct_zero] at h1
    have hx : (∑ i, c i • b i) = 0 := by
      by_contra hne
      exact absurd h1 (ne_of_lt (hpos _ hne))
    exact hc (funext ((Fintype.linearIndependent_iff.mp b.linearIndependent) c hx))
  have hGmap : G = (Rat.castHom ℝ).mapMatrix Gq := by
    ext i j
    rfl
  have hdet : G.det ≠ 0 := by
    rw [hGmap, ← RingHom.map_det]
    simpa using hdetq
  have hpsd : G.PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
    · ext i j
      simp [hG, Matrix.conjTranspose_apply, hsymm (b j) (b i)]
    · intro x
      have hden : DenseRange (Pi.map (fun (_ : Fin d) (q : ℚ) => (q : ℝ))) :=
        DenseRange.piMap (fun _ => Rat.denseRange_cast)
      refine hden.induction_on (p := fun x => 0 ≤ star x ⬝ᵥ (G *ᵥ x)) x ?_ ?_
      · apply isClosed_le continuous_const
        simp only [star_trivial, dotProduct, Matrix.mulVec]
        fun_prop
      · intro c
        have h1 : star (Pi.map (fun (_ : Fin d) (q : ℚ) => (q : ℝ)) c) ⬝ᵥ
            (G *ᵥ (Pi.map (fun (_ : Fin d) (q : ℚ) => (q : ℝ)) c)) = ((c ⬝ᵥ (Gq *ᵥ c) : ℚ) : ℝ) := by
          simp [dotProduct, Matrix.mulVec, hG, hGq, Pi.map]
        rw [h1, hquad]
        exact_mod_cast hnn _
  obtain ⟨A, hA⟩ := posSemidef_eq_transpose_mul G hpsd
  let w : Fin d → EuclideanSpace ℝ (Fin d) := fun i => WithLp.toLp 2 (fun r => A r i)
  have hw : ∀ i j, ⟪w i, w j⟫_ℝ = ((B (b i) (b j) : ℚ) : ℝ) := by
    intro i j
    have h1 : G i j = ∑ r, A r i * A r j := by
      rw [hA, Matrix.mul_apply]
      rfl
    have h2 : G i j = ((B (b i) (b j) : ℚ) : ℝ) := rfl
    rw [← h2, h1]
    show ⟪WithLp.toLp 2 (fun r => A r i), WithLp.toLp 2 (fun r => A r j)⟫_ℝ = _
    rw [EuclideanSpace.inner_toLp_toLp]
    simp [dotProduct, mul_comm]
  have hli : LinearIndependent ℝ w := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    by_contra hne
    have hc0 : c ≠ 0 := fun h => hne (fun i => congrFun h i)
    apply hdet
    apply Matrix.exists_mulVec_eq_zero_iff.mp
    refine ⟨c, hc0, ?_⟩
    ext j
    have h1 : ⟪w j, ∑ i, c i • w i⟫_ℝ = 0 := by rw [hc, inner_zero_right]
    rw [inner_sum] at h1
    simp only [real_inner_smul_right, hw] at h1
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
    rw [← h1]
    refine Finset.sum_congr rfl fun i _ => by simp [hG, mul_comm]
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  let bE : Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)) :=
    basisOfLinearIndependentOfCardEqFinrank hli (by simp)
  have hbE : ∀ i, bE i = w i := fun i => by simp [bE]
  let M : Submodule ℤ (EuclideanSpace ℝ (Fin d)) := Submodule.span ℤ (Set.range bE)
  have hdisc : DiscreteTopology M := inferInstance
  have hspan : Submodule.span ℝ (M : Set (EuclideanSpace ℝ (Fin d))) = ⊤ := by
    rw [Submodule.span_span_of_tower]
    exact bE.span_eq
  let φ : V → EuclideanSpace ℝ (Fin d) := fun x => ∑ i, ((b.repr x i : ℚ) : ℝ) • w i
  have hφ : ∀ x y, ⟪φ x, φ y⟫_ℝ = ((B x y : ℚ) : ℝ) := by
    intro x y
    have h1 : B x y = ∑ i, ∑ j, b.repr x i * b.repr y j * B (b i) (b j) := by
      rw [← bilinear_sum_smul_expand, b.sum_repr, b.sum_repr]
    rw [h1]
    simp only [φ, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right, hw]
    push_cast
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hφsum : ∀ c : Fin d → ℚ, φ (∑ i, c i • b i) = ∑ i, (c i : ℝ) • w i := by
    intro c
    simp only [φ, b.repr_sum_self]
  have hφb : ∀ i, φ (b i) = w i := by
    intro i
    have h1 : b i = ∑ j, (Pi.single i (1 : ℚ) : Fin d → ℚ) j • b j := by
      simp [Pi.single_apply]
    rw [h1, hφsum]
    simp [Pi.single_apply, apply_ite (Rat.cast : ℚ → ℝ)]
  have hsolve : ∀ n : Fin d → ℤ, ∃ x : V, ∀ i, B x (b i) = n i := by
    intro n
    refine ⟨∑ i, (Gq⁻¹ *ᵥ (fun j => (n j : ℚ))) i • b i, fun j => ?_⟩
    have h1 : Gq *ᵥ (Gq⁻¹ *ᵥ (fun j => (n j : ℚ))) = fun j => (n j : ℚ) := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdetq), Matrix.one_mulVec]
    have h2 := congrFun h1 j
    rw [← h2]
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
    conv_rhs => rw [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun i _ => by
      rw [hsymm (b i) (b j)]
      simp only [hGq, Matrix.of_apply]
      ring
  have hlow : ∀ y ∈ PI.dualZ M, y ≠ 0 → κ ≤ ‖y‖ := by
    intro y hy hy0
    have h1 : ∀ i, ∃ z : ℤ, ⟪y, bE i⟫_ℝ = z := fun i => hy (bE i) (Submodule.subset_span ⟨i, rfl⟩)
    choose n hn using h1
    obtain ⟨x, hx⟩ := hsolve n
    have hxy : φ x = y := by
      refine InnerProductSpace.ext_inner_right_basis bE fun i => ?_
      rw [hn i, hbE i, ← hφb i, hφ, hx]
      push_cast
      rfl
    have hx0 : x ≠ 0 := by
      rintro rfl
      apply hy0
      rw [← hxy]
      simp [φ]
    have h2 := hdual x hx0 (fun i => ⟨n i, hx i⟩)
    rw [← hφ, hxy, real_inner_self_eq_norm_sq] at h2
    by_contra hc
    have hc' : ‖y‖ < κ := not_le.mp hc
    nlinarith [norm_nonneg y]
  have hs1 : κ ≤ PI.succMin (PI.dualZ M) 1 := by
    unfold PI.succMin
    apply le_csInf
    · obtain ⟨x, hx⟩ := hsolve (fun _ => 1)
      have hx0 : x ≠ 0 := by
        rintro rfl
        have := hx ⟨0, hd⟩
        simp at this
      have hφx0 : φ x ≠ 0 := by
        intro h
        have h1 := hφ x x
        rw [h, inner_zero_left] at h1
        have h2 := hpos x hx0
        have h3 : (0 : ℝ) < ((B x x : ℚ) : ℝ) := by exact_mod_cast h2
        linarith
      refine ⟨‖φ x‖, norm_nonneg _, fun _ => φ x, fun _ => ?_, ?_, fun _ => le_rfl⟩
      · intro y hy
        refine Submodule.span_induction (p := fun y _ => ∃ z : ℤ, ⟪φ x, y⟫_ℝ = z) ?_ ?_ ?_ ?_ hy
        · rintro _ ⟨i, rfl⟩
          exact ⟨1, by rw [hbE, ← hφb, hφ, hx]; simp⟩
        · exact ⟨0, by simp⟩
        · rintro a c _ _ ⟨z1, h1⟩ ⟨z2, h2⟩
          exact ⟨z1 + z2, by rw [inner_add_right, h1, h2]; push_cast; ring⟩
        · rintro k a _ ⟨z, h⟩
          exact ⟨k * z, by rw [← Int.cast_smul_eq_zsmul ℝ k a, real_inner_smul_right, h]; push_cast; ring⟩
      · exact linearIndependent_unique_iff.mpr hφx0
    · rintro t ⟨_, v, hv, hvli, hvt⟩
      exact (hlow (v 0) (hv 0) (hvli.ne_zero 0)).trans (hvt 0)
  have hmain := hT d M hdisc hspan d hd le_rfl
  rw [show d + 1 - d = 1 by omega] at hmain
  have hs0 : 0 ≤ PI.succMin M d := Real.sInf_nonneg (fun t ht => ht.1)
  have hR : PI.succMin M d ≤ d / κ := by
    rw [le_div_iff₀ hκ]
    exact (mul_le_mul_of_nonneg_left hs1 hs0).trans hmain
  have hfin : (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (d / κ + 1) ∩
      (M : Set (EuclideanSpace ℝ (Fin d)))).Finite := ZSpan.setFinite_inter bE Metric.isBounded_closedBall
  obtain ⟨ε, hε, hgap⟩ := exists_gap_above_finite_set _ (hfin.image norm) (d / κ)
  have hne : {t : ℝ | 0 ≤ t ∧ ∃ v : Fin d → EuclideanSpace ℝ (Fin d),
      (∀ j, v j ∈ M) ∧ LinearIndependent ℝ v ∧ ∀ j, ‖v j‖ ≤ t}.Nonempty :=
    ⟨∑ i, ‖bE i‖, Finset.sum_nonneg (fun _ _ => norm_nonneg _), bE,
      fun j => Submodule.subset_span ⟨j, rfl⟩, bE.linearIndependent,
      fun j => Finset.single_le_sum (f := fun i => ‖bE i‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ j)⟩
  have hlt : PI.succMin M d < d / κ + min ε 1 := by
    have := lt_min hε one_pos
    linarith
  obtain ⟨t, ⟨_, v, hvM, hvli, hvt⟩, htlt⟩ := exists_lt_of_csInf_lt hne hlt
  have hvR : ∀ j, ‖v j‖ ≤ d / κ := by
    intro j
    have h1 := hvt j
    have h2 := min_le_left ε 1
    have h3 := min_le_right ε 1
    refine hgap _ ⟨v j, ⟨?_, hvM j⟩, rfl⟩ (by linarith)
    rw [Metric.mem_closedBall, dist_zero_right]
    linarith
  have hex : ∀ j, ∃ n : Fin d → ℤ, ∑ i, n i • bE i = v j :=
    fun j => (Submodule.mem_span_range_iff_exists_fun ℤ).mp (hvM j)
  choose n hn using hex
  have hφy : ∀ j, φ (∑ i, ((n j i : ℤ) : ℚ) • b i) = v j := by
    intro j
    rw [hφsum, ← hn j]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hbE, ← Int.cast_smul_eq_zsmul ℝ]
    push_cast
    rfl
  refine ⟨fun j => ∑ i, ((n j i : ℤ) : ℚ) • b i, fun j => ?_, ?_, fun j => ?_⟩
  · exact Submodule.sum_mem _ fun i _ => by
      rw [Int.cast_smul_eq_zsmul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · rw [Fintype.linearIndependent_iff]
    intro q hq
    have h2 : ∑ j, q j • ∑ i, ((n j i : ℤ) : ℚ) • b i = ∑ i, (∑ j, q j * (n j i : ℚ)) • b i := by
      simp only [Finset.smul_sum, smul_smul, Finset.sum_smul]
      exact Finset.sum_comm
    rw [h2] at hq
    have h3 := Fintype.linearIndependent_iff.mp b.linearIndependent _ hq
    have h1 : ∑ j, (q j : ℝ) • v j = 0 := by
      calc ∑ j, (q j : ℝ) • v j = ∑ i, ((∑ j, q j * (n j i : ℚ) : ℚ) : ℝ) • w i := by
            simp only [← hφy, hφsum, Finset.smul_sum, smul_smul]
            push_cast
            simp only [Finset.sum_smul]
            exact Finset.sum_comm
        _ = 0 := by simp [h3]
    have h4 := Fintype.linearIndependent_iff.mp hvli _ h1
    intro j
    exact_mod_cast h4 j
  · rw [← hφ, hφy, real_inner_self_eq_norm_sq, ← div_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hvR j) 2
end Formalism.MainNotions.flipTwoThree
