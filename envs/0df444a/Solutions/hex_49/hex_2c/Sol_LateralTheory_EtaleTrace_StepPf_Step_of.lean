-- Prove2me | solution 1 for LateralTheory.EtaleTrace.StepPf.Step_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T19:39:22.10532+00:00
-- url     : https://prove2.me/submissions/64cd6b75-d808-4c5a-b617-08e25c881fe9

import Definitions.hex_94.hex_e0.Def_Development_EtaleCohomology_EtaleTrace_LCoverCut
import Definitions.hex_8a.hex_1f.Def_Development_EtaleCohomology_EtaleTrace_StepPf
import Theorems.hex_68.hex_98.Thm_P2M_LateralTheory_EtaleTrace_StepPf_eval__mul_left_39d1a74d7861
import Theorems.hex_6a.hex_e5.Thm_LateralTheory_EtaleTrace_StepPf_jet_sub
import Theorems.hex_bf.hex_a0.Thm_LateralTheory_EtaleTrace_StepPf_exists_c
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
noncomputable section
open MvPolynomial
open LateralTheory LateralTheory.EtaleTrace LateralTheory.EtaleTrace.StepPf
namespace LateralTheory.EtaleTrace.StepPf
theorem _root_.solution : LateralTheory.EtaleTrace.Cov.Step := by
  intro k K _ _ _ _ n v m F hF0 hFh hFv hli
  obtain ⟨a, ha, j0, hj0⟩ := Fintype.not_linearIndependent_iff.mp hli
  obtain ⟨c, hcF, hcl, hcs⟩ := exists_c F hF0 a j0 hj0
  set e : k := (c (Fin.last n))⁻¹ with he
  set d : Fin (n + 1) → k := fun j => e * c j with hd
  have hdl : d (Fin.last n) = 1 := inv_mul_cancel₀ hcl
  have hdF : eval d F ≠ 0 := by
    have h := eval₂_mul_left (RingHom.id k) c e hFh
    change eval₂ (RingHom.id k) d F ≠ 0
    rw [show (fun j => e * c j) = d from rfl] at h
    rw [h]
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hcl)) hcF
  set s : K := ∑ j, a j * algebraMap k K (d j) with hsdef
  have hs0 : s ≠ 0 := by
    have : s = algebraMap k K e * ∑ j, a j * algebraMap k K (c j) := by
      simp only [hsdef, hd, map_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [this]
    exact mul_ne_zero ((map_ne_zero _).mpr (inv_ne_zero hcl)) hcs
  set w : Fin n → K := fun j => v j.castSucc - algebraMap k K (d j.castSucc) * v (Fin.last n) with hw
  have hjw : ∀ j, LateralTheory.EtaleTrace.Cov.jet k w j =
      LateralTheory.EtaleTrace.Cov.jet k v j.castSucc - algebraMap k K (d j.castSucc) • LateralTheory.EtaleTrace.Cov.jet k v (Fin.last n) := by
    intro j
    exact jet_sub _ _ _
  have h1 : ∀ j : Fin n, LateralTheory.EtaleTrace.Cov.jet k v j.castSucc =
      LateralTheory.EtaleTrace.Cov.jet k w j + algebraMap k K (d j.castSucc) • LateralTheory.EtaleTrace.Cov.jet k v (Fin.last n) := by
    intro j; rw [hjw]; abel
  have hlast : s • LateralTheory.EtaleTrace.Cov.jet k v (Fin.last n) = -(∑ j : Fin n, a j.castSucc • LateralTheory.EtaleTrace.Cov.jet k w j) := by
    have hs : s = ∑ j : Fin n, a j.castSucc * algebraMap k K (d j.castSucc) + a (Fin.last n) := by
      rw [hsdef, Fin.sum_univ_castSucc, hdl, map_one, mul_one]
    rw [Fin.sum_univ_castSucc] at ha
    simp_rw [h1, smul_add, Finset.sum_add_distrib, smul_smul] at ha
    rw [hs, add_smul, Finset.sum_smul, eq_neg_iff_add_eq_zero, ← ha]
    abel
  refine ⟨w, ?_, ?_, ?_⟩
  · intro j
    refine Submodule.sub_mem _ (Submodule.subset_span ⟨_, rfl⟩) ?_
    rw [← Algebra.smul_def]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  · apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      rw [hjw]
      exact Submodule.sub_mem _ (Submodule.subset_span ⟨_, rfl⟩)
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))
    · have hL : LateralTheory.EtaleTrace.Cov.jet k v (Fin.last n) ∈ Submodule.span K (Set.range (LateralTheory.EtaleTrace.Cov.jet k w)) := by
        have : LateralTheory.EtaleTrace.Cov.jet k v (Fin.last n) = s⁻¹ • (s • LateralTheory.EtaleTrace.Cov.jet k v (Fin.last n)) := by
          rw [smul_smul, inv_mul_cancel₀ hs0, one_smul]
        rw [this, hlast]
        refine Submodule.smul_mem _ _ (Submodule.neg_mem _ (Submodule.sum_mem _ fun j _ => ?_))
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
      rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      induction j using Fin.lastCases with
      | last => exact hL
      | cast j =>
        rw [h1]
        exact Submodule.add_mem _ (Submodule.subset_span ⟨j, rfl⟩) (Submodule.smul_mem _ _ hL)
  · intro O hO hk ⟨i, hvi, hvO⟩
    let ι : k →+* O := (algebraMap k K).codRestrict O hk
    let U : Fin (n + 1) → O := fun j => ⟨v j / v i, hvO j⟩
    have hUF : eval₂ ι U F = 0 := by
      apply Subtype.val_injective
      have h := eval₂_comp_left O.subtype ι U F
      change O.subtype (eval₂ ι U F) = 0
      rw [h]
      have h2 : O.subtype.comp ι = algebraMap k K := by ext x; rfl
      have h3 : (O.subtype ∘ U) = fun j => (v i)⁻¹ * v j := by
        funext j; simp [U, div_eq_inv_mul]
      rw [h2, h3, eval₂_mul_left _ _ _ hFh, ← aeval_def, hFv, mul_zero]
    let W : Fin n → O := fun l => U l.castSucc - ι (d l.castSucc) * U (Fin.last n)
    have hWv : ∀ l, (W l : K) = w l / v i := by
      intro l
      simp only [W, U, ι, hw, AddSubgroupClass.coe_sub, MulMemClass.coe_mul, RingHom.codRestrict_apply]
      ring
    by_contra hcon
    push Not at hcon
    have hWm : ∀ l, IsLocalRing.residue O (W l) = 0 := by
      intro l
      rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      intro hu
      obtain ⟨y, hy⟩ := hu.exists_right_inv
      have hval : w l / v i * (y : K) = 1 := by
        rw [← hWv]
        exact congrArg Subtype.val hy
      have hwl : w l ≠ 0 := by
        intro h0; rw [h0, zero_div, zero_mul] at hval; exact zero_ne_one hval
      obtain ⟨j, hj⟩ := hcon l hwl
      apply hj
      have : v j / w l = v j / v i * (y : K) := by
        rw [eq_comm, eq_div_iff hwl]
        calc v j / v i * (y : K) * w l = v j * (w l / v i * (y : K)) := by ring
          _ = v j := by rw [hval, mul_one]
      rw [this]
      exact O.mul_mem (hvO j) y.2
    set π := IsLocalRing.residue O
    set t := π (U (Fin.last n))
    have hπU : (fun j => π (U j)) = fun j => t * (π.comp ι) (d j) := by
      funext j
      induction j using Fin.lastCases with
      | last => rw [hdl, map_one, mul_one]
      | cast l =>
        have := hWm l
        simp only [W, map_sub, map_mul, sub_eq_zero] at this
        rw [this, RingHom.comp_apply, mul_comm]
    have hmain : t ^ m * (π.comp ι) (eval d F) = 0 := by
      have h := eval₂_comp_left π ι U F
      rw [hUF, map_zero] at h
      have h' : (π ∘ U) = fun j => t * (π.comp ι) (d j) := hπU
      rw [h', eval₂_mul_left _ _ _ hFh] at h
      have h4 := eval₂_comp_left (π.comp ι) (RingHom.id k) d F
      rw [RingHom.comp_id] at h4
      rw [h]
      exact congrArg (t ^ m * ·) h4
    have hne : (π.comp ι) (eval d F) ≠ 0 := (map_ne_zero _).mpr hdF
    have ht : t = 0 := pow_eq_zero_iff'.mp ((mul_eq_zero.mp hmain).resolve_right hne) |>.1
    have hUi : π (U i) = 0 := by
      have := congrFun hπU i
      rw [this, ht, zero_mul]
    have : U i = 1 := Subtype.ext (by simp [U, div_self hvi])
    rw [this, map_one] at hUi
    exact one_ne_zero hUi
end LateralTheory.EtaleTrace.StepPf
