-- Prove2me | solution 1 for Nikodym.LowerBound.sum_choose_le_homHilbert
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T02:35:44.050135+00:00
-- url     : https://prove2.me/submissions/f84eb42c-be7e-467c-b862-5797fa7ed992

import Definitions.hex_97.hex_42.Def_Nikodym_LowerBound_Algebra_FreeFiber
import Definitions.hex_1b.hex_d4.Def_Nikodym_LowerBound_Algebra_GradedNorm
import Definitions.hex_39.hex_c7.Def_Nikodym_LowerBound_Algebra_Homogenization
import Definitions.hex_82.hex_b4.Def_Nikodym_LowerBound_Algebra_LinearNormalization
import Definitions.hex_0f.hex_ee.Def_Nikodym_LowerBound_Hilbert_DegreeUpper
import Theorems.hex_6b.hex_bc.Thm_Nikodym_LowerBound_finrank_homogeneousSubmodule_succ
import Theorems.hex_b3.hex_88.Thm_P2M_Nikodym_LowerBound_mem_map_mk__of_isHomogeneousElem_dd9fe157a62d
import Theorems.hex_79.hex_cd.Thm_Nikodym_LowerBound_smul_smul_eq_smul_smul
import Theorems.hex_68.hex_0e.Thm_Nikodym_LowerBound_IsHomogeneousElem_mul
import Theorems.hex_fb.hex_7c.Thm_Nikodym_LowerBound_isHomogeneousElem_algebraMap
import Theorems.hex_cb.hex_9d.Thm_Nikodym_LowerBound_liftPt_apply
import Theorems.hex_10.hex_9f.Thm_Nikodym_LowerBound_liftPt_zero
import Theorems.hex_ce.hex_66.Thm_Nikodym_LowerBound_lineQuotEquiv_mk
attribute [local simp] Nikodym.LowerBound.liftPt_apply
attribute [local simp] Nikodym.LowerBound.liftPt_zero
attribute [local simp] Nikodym.LowerBound.lineQuotEquiv_mk



set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type*} [Field K] {n s : ℕ} {J : Ideal (MvPolynomial (Fin n) K)}
  {y : Fin s → MvPolynomial (Fin n) K}
set_option synthInstance.maxHeartbeats 200000
namespace Nikodym.LowerBound
theorem _root_.solution (hy : ∀ i, (y i).IsHomogeneous 1)
    [Algebra (MvPolynomial (Fin s) K) (MvPolynomial (Fin n) K ⧸ J)]
    (halg : algebraMap (MvPolynomial (Fin s) K) (MvPolynomial (Fin n) K ⧸ J) =
      (MvPolynomial.aeval fun i ↦ Ideal.Quotient.mk J (y i)).toRingHom)
    {Δ : ℕ} {r : Fin Δ → MvPolynomial (Fin n) K ⧸ J} {e : Fin Δ → ℕ}
    (hr : ∀ i, IsHomogeneousElem J (r i) (e i)) (hli : LinearIndependent (MvPolynomial (Fin s) K) r)
    {k : ℕ} (hs : s = k + 1) (t : ℕ) :
    ∑ i ∈ Finset.univ.filter (fun i ↦ e i ≤ t), (t - e i + k).choose k ≤ homHilbert J t := by
  subst hs
  classical
  set R_t := (homogeneousSubmodule (Fin n) K t).map (Ideal.Quotient.mkₐ K J).toLinearMap
  -- the source: forms of degree `t - e i` for each `i` with `e i ≤ t`
  let ι := {i : Fin Δ // e i ≤ t}
  let V := ∀ i : ι, homogeneousSubmodule (Fin (k + 1)) K (t - e i.1)
  let ψ : V →ₗ[K] MvPolynomial (Fin n) K ⧸ J :=
    { toFun := fun f ↦ ∑ i, (f i : MvPolynomial (Fin (k + 1)) K) • r i.1
      map_add' := fun f g ↦ by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        change ((f i + g i : homogeneousSubmodule (Fin (k + 1)) K (t - e i.1)) :
          MvPolynomial (Fin (k + 1)) K) • r i.1 = _
        simp only [Submodule.coe_add, Algebra.smul_def, map_add, add_mul]
      map_smul' := fun a f ↦ by
        rw [RingHom.id_apply, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        change ((a • f i : homogeneousSubmodule (Fin (k + 1)) K (t - e i.1)) :
          MvPolynomial (Fin (k + 1)) K) • r i.1 = _
        rw [Submodule.coe_smul, smul_smul_eq_smul_smul halg] }
  have hmem : ∀ f, ψ f ∈ R_t := by
    intro f
    change ∑ i : ι, (f i : MvPolynomial (Fin (k + 1)) K) • r i.1 ∈ R_t
    refine Submodule.sum_mem _ fun i _ ↦ mem_map_mkₐ_of_isHomogeneousElem ?_
    have h := (isHomogeneousElem_algebraMap hy halg (f i).2).mul (hr i.1)
    rw [← Algebra.smul_def, Nat.sub_add_cancel i.2] at h
    exact h
  have hinj : Function.Injective (ψ.codRestrict R_t hmem) := by
    rw [injective_iff_map_eq_zero]
    intro f hf
    have h0 : ∑ i, (f i : MvPolynomial (Fin (k + 1)) K) • (r ∘ Subtype.val) i = 0 :=
      congrArg Subtype.val hf
    have hli' : LinearIndependent (MvPolynomial (Fin (k + 1)) K)
        (r ∘ (Subtype.val : ι → Fin Δ)) :=
      hli.comp Subtype.val Subtype.val_injective
    funext i
    exact Subtype.ext (Fintype.linearIndependent_iff.mp hli' _ h0 i)
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_pi_fintype] at hle
  simp_rw [finrank_homogeneousSubmodule_succ] at hle
  rw [Finset.sum_subtype (p := fun i ↦ e i ≤ t) (Finset.univ.filter fun i ↦ e i ≤ t)
    (fun i ↦ by simp)]
  exact hle
end Nikodym.LowerBound
