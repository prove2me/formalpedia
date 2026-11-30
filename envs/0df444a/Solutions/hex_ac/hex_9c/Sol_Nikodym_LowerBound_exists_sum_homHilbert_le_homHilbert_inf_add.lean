-- Prove2me | solution 1 for Nikodym.LowerBound.exists_sum_homHilbert_le_homHilbert_inf_add
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T03:09:12.603527+00:00
-- url     : https://prove2.me/submissions/b4dc67d1-0258-4b22-89d0-f88f3fa77737

import Definitions.hex_29.hex_9d.Def_Nikodym_LowerBound_Algebra_HypersurfaceDegree
import Definitions.hex_82.hex_b4.Def_Nikodym_LowerBound_Algebra_LinearNormalization
import Definitions.hex_e3.hex_ae.Def_Nikodym_LowerBound_Algebra_PolyAsymptotics
import Definitions.hex_43.hex_a7.Def_Nikodym_LowerBound_Algebra_ComponentDegree
import Theorems.hex_f0.hex_0b.Thm_Nikodym_LowerBound_homHilbert_le_mul_choose
import Theorems.hex_7f.hex_aa.Thm_Nikodym_LowerBound_quotDim_le_of_le_of_le
import Theorems.hex_2d.hex_9f.Thm_Nikodym_LowerBound_homHilbert_inf_add_homHilbert_sup
import Theorems.hex_6a.hex_17.Thm_Nikodym_LowerBound_homHilbert_top
import Theorems.hex_cb.hex_9d.Thm_Nikodym_LowerBound_liftPt_apply
import Theorems.hex_10.hex_9f.Thm_Nikodym_LowerBound_liftPt_zero
import Theorems.hex_ce.hex_66.Thm_Nikodym_LowerBound_lineQuotEquiv_mk
import Theorems.hex_cd.hex_30.Thm_Nikodym_LowerBound_quotDim_le_of_forall_isPrime
attribute [local simp] Nikodym.LowerBound.liftPt_apply
attribute [local simp] Nikodym.LowerBound.liftPt_zero
attribute [local simp] Nikodym.LowerBound.lineQuotEquiv_mk



set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Module Filter
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type*} [Field K] {N : ℕ}
namespace Nikodym.LowerBound
theorem _root_.solution [Infinite K] {m : ℕ}
    (𝒬 : Finset (Ideal (MvPolynomial (Fin N) K)))
    (h𝒬 : ∀ Q ∈ 𝒬, Q.IsPrime ∧ Q.IsHomogeneous (homogeneousSubmodule (Fin N) K) ∧
      quotDim Q = m + 2) :
    ∃ C : ℕ, ∀ t, ∑ Q ∈ 𝒬, homHilbert Q t ≤ homHilbert (𝒬.inf id) t + C * (t + m).choose m := by
  classical
  induction 𝒬 using Finset.induction_on with
  | empty => exact ⟨0, fun t ↦ by simp⟩
  | insert Q s hQs ih =>
    obtain ⟨C, hC⟩ := ih fun Q' hQ' ↦ h𝒬 Q' (Finset.mem_insert_of_mem hQ')
    obtain ⟨hQp, hQh, hQd⟩ := h𝒬 Q (Finset.mem_insert_self Q s)
    have hAh : (s.inf id).IsHomogeneous (homogeneousSubmodule (Fin N) K) :=
      Finset.inf_induction (Ideal.IsHomogeneous.top _) (fun _ ha _ hb ↦ ha.inf hb)
        fun Q' hQ' ↦ (h𝒬 Q' (Finset.mem_insert_of_mem hQ')).2.1
    have hkey := homHilbert_inf_add_homHilbert_sup hQh hAh
    obtain ⟨C', hC'⟩ : ∃ C' : ℕ, ∀ t, homHilbert (Q ⊔ s.inf id) t ≤ C' * (t + m).choose m := by
      by_cases htop : Q ⊔ s.inf id = ⊤
      · exact ⟨0, fun t ↦ by rw [htop, homHilbert_top]; exact Nat.zero_le _⟩
      · refine homHilbert_le_mul_choose htop (hQh.sup hAh) ?_
        refine quotDim_le_of_forall_isPrime (fun q hq hle ↦ ?_) htop
        haveI := hq
        obtain ⟨Q', hQ's, hQ'q⟩ := (Ideal.IsPrime.inf_le' hq).mp (le_sup_right.trans hle)
        obtain ⟨hQ'p, -, hQ'd⟩ := h𝒬 Q' (Finset.mem_insert_of_mem hQ's)
        haveI := hQp
        haveI := hQ'p
        have hne : Q ≠ Q' := fun h ↦ hQs (h ▸ hQ's)
        have := quotDim_le_of_le_of_le hQd hQ'd hne (le_sup_left.trans hle) hQ'q
        omega
    refine ⟨C + C', fun t ↦ ?_⟩
    rw [Finset.sum_insert hQs, Finset.inf_insert, id_eq, add_mul]
    have h1 := hC t
    have h2 := hkey t
    have h3 := hC' t
    omega
end Nikodym.LowerBound
