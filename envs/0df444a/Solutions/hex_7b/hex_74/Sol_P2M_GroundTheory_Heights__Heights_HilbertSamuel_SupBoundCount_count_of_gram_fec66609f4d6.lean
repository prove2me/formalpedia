-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_SupBoundCount_count_of_gram_fec66609f4d6
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T11:53:28.666898+00:00
-- url     : https://prove2.me/submissions/e4986abd-6717-40c5-a667-10cccc786913

import Mathlib
import Definitions.hex_84.hex_2a.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_SupBoundCountIntegrals
import Definitions.hex_46.hex_d9.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PMinkowskiCount
import Definitions.hex_3c.hex_eb.Def_GroundTheory_HeightsAndTheta_Heights_CovolumeGram
import Definitions.hex_d3.hex_26.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_ABridgeStB
import Definitions.hex_9b.hex_6b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_SupBoundCountLattice
import Theorems.hex_bf.hex_6a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SupBoundCount_exists_gram_f251f4c7ce4e
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_50.hex_4b.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_MinkowskiCount_finite_latticePoints_4885546fbfad
import Theorems.hex_a3.hex_92.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_MinkowskiCount_proof_01169b87d790
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_a9.hex_8c.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SupBoundBlock_proof_b3ca7df9965c
import Theorems.hex_d4.hex_32.Thm_P2M_GroundTheory_Heights__Heights_covolume_eq_sqrt_det_gram_f70fe7996734
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry MeasureTheory Filter Topology Matrix
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.SupBoundCount
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {Ω : Type} [Field Ω] [CharZero Ω]
variable {D : ℕ}
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.SupBoundCount
theorem _root_.solution {r : ℕ} {G : Matrix (Fin r) (Fin r) ℝ} (hG : G.PosDef) {ρ : ℝ} (hρ : 0 < ρ)
    (P : (Fin r → ℤ) → Prop)
    (hP1 : ∀ m : Fin r → ℤ, (fun k => (m k : ℝ)) ⬝ᵥ (G *ᵥ fun k => (m k : ℝ)) ≤ ρ ^ 2 → P m)
    (hP2 : ∀ m : Fin r → ℤ, P m → (fun k => (m k : ℝ)) ⬝ᵥ (G *ᵥ fun k => (m k : ℝ)) ≤ 1) :
    {m | P m}.Finite ∧
      Real.log (unitBallVolume r) + r * Real.log (ρ / 2) - (1 / 2) * Real.log G.det ≤
        Real.log (Nat.card {m // P m}) := by
  classical
  obtain ⟨B, hB⟩ := exists_gram hG
  have hli : LinearIndependent ℝ B := Matrix.linearIndependent_of_posDef_gram (hB ▸ hG)
  have hcard : Fintype.card (Fin r) = Module.finrank ℝ (EuclideanSpace ℝ (Fin r)) := by simp
  obtain ⟨Bb, hBb⟩ : ∃ Bb : Module.Basis (Fin r) ℝ (EuclideanSpace ℝ (Fin r)), ⇑Bb = B :=
    ⟨basisOfLinearIndependentOfCardEqFinrank' B hli hcard, coe_basisOfLinearIndependentOfCardEqFinrank' _ _ _⟩
  let e : (Fin r → ℤ) → EuclideanSpace ℝ (Fin r) := fun m => ∑ k, m k • B k
  have hnorm : ∀ m, ‖e m‖ ^ 2 = (fun k => (m k : ℝ)) ⬝ᵥ (G *ᵥ fun k => (m k : ℝ)) := by
    intro m
    rw [← real_inner_self_eq_norm_sq, ← hB]
    simp only [e, sum_inner, inner_sum, dotProduct, mulVec, Matrix.gram_apply, Finset.mul_sum, zsmul_eq_mul]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    rw [← Int.cast_smul_eq_zsmul ℝ (m l), ← Int.cast_smul_eq_zsmul ℝ (m k), real_inner_smul_left,
      real_inner_smul_right, real_inner_comm (B l) (B k)]
    ring
  have hmem : ∀ x, x ∈ Submodule.span ℤ (Set.range Bb) ↔ ∃ m, e m = x := by
    intro x
    rw [hBb, Submodule.mem_span_range_iff_exists_fun]
  have hliZ : LinearIndependent ℤ B := hli.restrict_scalars' ℤ
  have heinj : Function.Injective e := by
    intro m m' h
    have h0 : ∑ k, (m k - m' k) • B k = 0 := by
      simp only [sub_smul, Finset.sum_sub_distrib]
      exact sub_eq_zero.2 h
    funext k
    exact sub_eq_zero.1 (Fintype.linearIndependent_iff.1 hliZ _ h0 k)
  have hfinP : {m | P m}.Finite := by
    refine ((MinkowskiCount.finite_latticePoints (Submodule.span ℤ (Set.range Bb)) 1).preimage
      heinj.injOn).subset fun m hm => ⟨(hmem _).2 ⟨m, rfl⟩, ?_⟩
    have h1 := hP2 m hm
    rw [← hnorm] at h1
    nlinarith [norm_nonneg (e m)]
  refine ⟨hfinP, ?_⟩
  have hM := MinkowskiCount.proof.1 (EuclideanSpace ℝ (Fin r)) (Submodule.span ℤ (Set.range Bb)) ρ hρ
  rw [finrank_euclideanSpace_fin] at hM
  have hcov : ZLattice.covolume (Submodule.span ℤ (Set.range Bb)) = Real.sqrt G.det := by
    rw [covolume_eq_sqrt_det_gram _ (Bb.restrictScalars ℤ), ← hB]
    congr 3
    funext k
    simp [Module.Basis.restrictScalars_apply, hBb]
  rw [hcov, Real.log_sqrt hG.det_pos.le] at hM
  have hT : {x | x ∈ Submodule.span ℤ (Set.range Bb) ∧ ‖x‖ ≤ ρ} = e '' {m | ‖e m‖ ≤ ρ} := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_image]
    constructor
    · rintro ⟨hx, hxn⟩
      obtain ⟨m, rfl⟩ := (hmem x).1 hx
      exact ⟨m, hxn, rfl⟩
    · rintro ⟨m, hm, rfl⟩
      exact ⟨(hmem _).2 ⟨m, rfl⟩, hm⟩
  rw [hT, Set.ncard_image_of_injective _ heinj] at hM
  have hsub : {m | ‖e m‖ ≤ ρ} ⊆ {m | P m} := fun m hm => by
    refine hP1 m ?_
    rw [← hnorm]
    have : ‖e m‖ ≤ ρ := hm
    nlinarith [norm_nonneg (e m)]
  have hpos : 0 < ({m | ‖e m‖ ≤ ρ}.ncard : ℝ) := by
    have h0 : (0 : Fin r → ℤ) ∈ {m | ‖e m‖ ≤ ρ} := by
      simp [e, hρ.le]
    exact_mod_cast Set.ncard_pos (hfinP.subset hsub) |>.2 ⟨_, h0⟩
  have hle : ({m | ‖e m‖ ≤ ρ}.ncard : ℝ) ≤ (Nat.card {m // P m} : ℝ) := by
    show _ ≤ ((Nat.card ↥{m | P m} : ℕ) : ℝ)
    rw [Nat.card_coe_set_eq]
    exact_mod_cast Set.ncard_le_ncard hsub hfinP
  have := Real.log_le_log hpos hle
  linarith
end GroundTheory.Heights₂.Heights.HilbertSamuel.SupBoundCount
