-- Prove2me | solution 1 for PositivityTheory.RgHe3.comp_proof
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:57:00.422007+00:00
-- url     : https://prove2.me/submissions/b4cbf5a4-20d9-4d31-aa25-9063ea1aa656

import Definitions.hex_15.hex_70.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_Descent
import Mathlib.Analysis.InnerProductSpace.JointEigenspace
import Definitions.hex_4d.hex_4d.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_CasimirCommutation_CommCasimirCasimirK
import Theorems.hex_15.hex_a8.Thm_PositivityTheory_RgHe3_CompactOperatorsAlt_qf_eq
import Theorems.hex_24.hex_03.Thm_PositivityTheory_RgHe3_CompactOperatorsAlt_Bq_eq
import Theorems.hex_58.hex_bd.Thm_PositivityTheory_RgHe3_CompactOperatorsAlt_glRep_diag
import Theorems.hex_b5.hex_9e.Thm_PositivityTheory_RgHe3_CompactOperatorsAlt_comm_casimir_casimirK
import Theorems.hex_fb.hex_90.Thm_PositivityTheory_RgHe3_CompactOperatorsAlt_comm_Qop
import Theorems.hex_04.hex_a1.Thm_PositivityTheory_RgHe3_CompactOperatorsAlt_orth
import Theorems.hex_01.hex_6f.Thm_PositivityTheory_RgHe3_CompactOperatorsAlt_real_of_eigen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
open Finset Module.End
open scoped InnerProductSpace
namespace PositivityTheory.RgHe3
open ReciprocityTheory.ChartRestriction.DS
namespace CompactOperatorsAlt
variable {n : ℕ} {M : Type} [NormedAddCommGroup M] [InnerProductSpace ℂ M]
end CompactOperatorsAlt
private theorem commute_E_casimir_of_isGlRep {n : ℕ} {M : Type} [NormedAddCommGroup M] [InnerProductSpace ℂ M]
    {E : Fin n → Fin n → Module.End ℂ M} (hE : IsGlRep E) (c d : Fin n) :
    Commute (E c d) (casimir E) := by
  have key : ∀ a b, E c d * (E a b * E b a) - E a b * E b a * E c d =
      ((if d = a then E c b else 0) - (if b = c then E a d else 0)) * E b a +
        E a b * ((if d = b then E c a else 0) - (if a = c then E b d else 0)) := by
    intro a b
    rw [← hE c d a b, ← hE c d b a]
    noncomm_ring
  show E c d * casimir E = casimir E * E c d
  rw [← sub_eq_zero, casimir, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, key]
  simp [sub_mul, mul_sub, add_mul, mul_add, Finset.sum_add_distrib, Finset.sum_sub_distrib, ite_mul,
    mul_ite]
private theorem commute_E_diag_E_mul_E_of_isGlRep {n : ℕ} {M : Type} [NormedAddCommGroup M] [InnerProductSpace ℂ M]
    {E : Fin n → Fin n → Module.End ℂ M} (hE : IsGlRep E) (c a b : Fin n) :
    Commute (E c c) (E a b * E b a) := by
  have h1 := hE c c a b
  have h2 := hE c c b a
  show E c c * (E a b * E b a) = E a b * E b a * E c c
  rw [← sub_eq_zero]
  have h3 : E c c * (E a b * E b a) - E a b * E b a * E c c =
      (E c c * E a b - E a b * E c c) * E b a + E a b * (E c c * E b a - E b a * E c c) := by
    noncomm_ring
  rw [h3, h1, h2]
  clear h1 h2 h3 hE
  split_ifs <;> subst_vars <;> simp_all
end PositivityTheory.RgHe3
end
end

set_option autoImplicit false
noncomputable section
open Finset Module.End
open scoped InnerProductSpace
open PositivityTheory PositivityTheory.RgHe3
open ReciprocityTheory.ChartRestriction.DS
open CompactOperatorsAlt
namespace PositivityTheory.RgHe3
theorem _root_.solution : SqId → Comp := by
  intro _ n ε M _ _ E hE hU μ S x hx0 hK hq
  obtain ⟨F, hFd, hFK, hxF⟩ := hK
  have hstab : ∀ o, ∀ v ∈ F, Aop ε E o v ∈ F := by
    intro o v hv
    cases o with
    | none =>
      show casimirK ε E v ∈ F
      rw [casimirK, LinearMap.sum_apply]
      refine Submodule.sum_mem _ fun a _ => ?_
      rw [LinearMap.sum_apply]
      refine Submodule.sum_mem _ fun b hb => ?_
      have hε : ε b = ε a := (Finset.mem_filter.mp hb).2
      exact hFK a b hε.symm _ (hFK b a hε v hv)
    | some c => exact hFK c c rfl v hv
  have hsa : ∀ o (u v : M), ⟪Aop ε E o u, v⟫_ℂ = ⟪u, Aop ε E o v⟫_ℂ := by
    intro o u v
    cases o with
    | none =>
      show ⟪casimirK ε E u, v⟫_ℂ = ⟪u, casimirK ε E v⟫_ℂ
      simp only [casimirK, LinearMap.sum_apply, sum_inner, inner_sum, Module.End.mul_apply]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b hb => ?_
      have hε : ε b = ε a := (Finset.mem_filter.mp hb).2
      rw [hU a b, hU b a u]
      simp [adjSign, hε]
    | some c =>
      show ⟪E c c u, v⟫_ℂ = ⟪u, E c c v⟫_ℂ
      rw [hU c c]
      simp [adjSign]
  have hKc : ∀ c, Commute (E c c) (casimirK ε E) := fun c =>
    Commute.sum_right _ _ _ fun a _ => Commute.sum_right _ _ _ fun b _ => commute_E_diag_E_mul_E_of_isGlRep hE c a b
  have hcomm : ∀ o o', Commute (Aop ε E o) (Aop ε E o') := by
    intro o o'
    cases o with
    | none =>
      cases o' with
      | none => exact Commute.refl _
      | some d => exact (hKc d).symm
    | some c =>
      cases o' with
      | none => exact hKc c
      | some d => exact glRep_diag hE d c
  have hQ : ∀ o, Commute (Aop ε E o) (Qop ε E μ) := by
    intro o
    cases o with
    | none => exact comm_Qop ε μ _ (Commute.refl _) (comm_casimir_casimirK hE ε) fun a => (hKc a).symm
    | some c => exact comm_Qop ε μ _ (hKc c) (commute_E_casimir_of_isGlRep hE c c) fun a => glRep_diag hE a c
  let T : Option (Fin n) → Module.End ℂ F := fun o => (Aop ε E o).restrict (hstab o)
  have hTs : ∀ o, (T o).IsSymmetric := fun o u v => by
    simp only [T, Submodule.coe_inner, LinearMap.restrict_coe_apply]
    exact hsa o u v
  have hTc : Pairwise (Function.onFun Commute T) := fun o o' _ => by
    show T o * T o' = T o' * T o
    ext u
    simp only [T, Module.End.mul_apply, LinearMap.restrict_coe_apply]
    rw [← Module.End.mul_apply, (hcomm o o').eq, Module.End.mul_apply]
  haveI := hFd
  have htop := LinearMap.IsSymmetric.iSup_iInf_eq_top_of_commute hTs hTc
  have hx : (⟨x, hxF⟩ : F) ∈ ⨆ χ : Option (Fin n) → ℂ, ⨅ i, Module.End.eigenspace (T i) (χ i) := by
    rw [htop]
    exact Submodule.mem_top
  obtain ⟨f, hfmem, hfsum⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).mp hx
  set s := f.support with hs
  let c : (Option (Fin n) → ℂ) → M := fun χ => ((f χ : F) : M)
  have hxs : x = ∑ χ ∈ s, c χ := by
    have h := congrArg Subtype.val hfsum
    rw [Finsupp.sum, Submodule.coe_sum] at h
    exact h.symm
  have heig : ∀ χ o, Aop ε E o (c χ) = χ o • c χ := by
    intro χ o
    have h := (Submodule.mem_iInf _).mp (hfmem χ) o
    rw [Module.End.mem_eigenspace_iff] at h
    have h2 := congrArg Subtype.val h
    simpa [T, LinearMap.restrict_coe_apply] using h2
  have hne : ∀ χ ∈ s, c χ ≠ 0 := by
    intro χ hχ h
    exact (Finsupp.mem_support_iff.mp hχ) (Subtype.ext h)
  have hoff : ∀ χ ψ, χ ≠ ψ → ∀ P : Module.End ℂ M, (∀ o, Commute (Aop ε E o) P) →
      ⟪c χ, P (c ψ)⟫_ℂ = 0 := by
    intro χ ψ hχψ P hP
    obtain ⟨o, ho⟩ := Function.ne_iff.mp hχψ
    exact orth (hsa o) (hP o) (heig χ o) (heig ψ o) ho
  have hdiagsum : ∀ P : Module.End ℂ M, (∀ o, Commute (Aop ε E o) P) →
      ⟪x, P x⟫_ℂ = ∑ χ ∈ s, ⟪c χ, P (c χ)⟫_ℂ := by
    intro P hP
    rw [hxs, map_sum, sum_inner]
    refine Finset.sum_congr rfl fun χ hχ => ?_
    rw [inner_sum]
    exact Finset.sum_eq_single χ (fun ψ _ hψ => hoff χ ψ (Ne.symm hψ) P hP) (fun h => absurd hχ h)
  have hqf : qf E μ x = ∑ χ ∈ s, qf E μ (c χ) := by
    rw [qf_eq, Bq_eq ε hU, hdiagsum _ hQ, map_sum]
    refine Finset.sum_congr rfl fun χ _ => ?_
    rw [qf_eq, Bq_eq ε hU]
  have hnorm : ‖x‖ ^ 2 = ∑ χ ∈ s, ‖c χ‖ ^ 2 := by
    have h := hdiagsum 1 (fun o => Commute.one_right _)
    simp only [Module.End.one_apply] at h
    have h2 := congrArg RCLike.re h
    rw [map_sum] at h2
    simp only [inner_self_eq_norm_sq] at h2
    exact h2
  have hgood : ∀ χ ∈ s, Good ε E (fun a => (χ (some a)).re) (χ none).re (c χ) := by
    intro χ hχ
    refine ⟨hne χ hχ, ⟨F, hFd, hFK, (f χ).2⟩, fun a => ?_, ?_⟩
    · rw [real_of_eigen (hsa _) (heig χ (some a)) (hne χ hχ)]
      exact heig χ (some a)
    · rw [real_of_eigen (hsa _) (heig χ none) (hne χ hχ)]
      exact heig χ none
  by_contra hcon
  push_neg at hcon
  have hlt : ∀ χ ∈ s, S * ‖c χ‖ ^ 2 < qf E μ (c χ) := fun χ hχ => hcon _ _ _ (hgood χ hχ)
  have hsne : s.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    apply hx0
    rw [hxs, h, Finset.sum_empty]
  have h := Finset.sum_lt_sum_of_nonempty hsne hlt
  rw [← Finset.mul_sum, ← hnorm, ← hqf] at h
  linarith
end PositivityTheory.RgHe3
