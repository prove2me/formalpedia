-- Prove2me | solution 1 for Formalism.CohomologicalDescent.LR.expL_real
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T03:34:58.577736+00:00
-- url     : https://prove2.me/submissions/f08c436d-9385-49dd-96b5-1c85ac392d65

import Definitions.hex_2f.hex_d1.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_XiOfDepth2
import Definitions.hex_31.hex_f4.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_LrjTransposeLift
import Theorems.hex_0b.hex_6a.Thm_Formalism_CohomologicalDescent_LD_ld_blockWt_anti
import Theorems.hex_41.hex_2b.Thm_Formalism_CohomologicalDescent_LR_dual_int_loc
import Theorems.hex_05.hex_3e.Thm_Formalism_CohomologicalDescent_LR_fock_word
import Theorems.hex_62.hex_4f.Thm_Formalism_CohomologicalDescent_LR_formB_apply
import Theorems.hex_a9.hex_65.Thm_Formalism_CohomologicalDescent_LR_hw_norm_pos
import Theorems.hex_7e.hex_29.Thm_Formalism_CohomologicalDescent_LR_le_locSpan
import Theorems.hex_d8.hex_f3.Thm_Formalism_CohomologicalDescent_LR_levZ_sub
import Theorems.hex_0b.hex_ac.Thm_Formalism_CohomologicalDescent_LR_liftWeyl
import Theorems.hex_ea.hex_7c.Thm_Formalism_CohomologicalDescent_LR_lower_triangular_integral
import Theorems.hex_08.hex_75.Thm_Formalism_CohomologicalDescent_LR_lrc_intQ_apply
import Theorems.hex_2c.hex_b8.Thm_Formalism_CohomologicalDescent_LR_lrj_hom_of_smul
import Theorems.hex_c4.hex_d6.Thm_Formalism_CohomologicalDescent_LR_lrj_transpose_lift
import Theorems.hex_16.hex_42.Thm_Formalism_CohomologicalDescent_LR_mem_MW
import Theorems.hex_0b.hex_a0.Thm_Formalism_CohomologicalDescent_LR_mem_locSpan
import Theorems.hex_2e.hex_e9.Thm_Formalism_CohomologicalDescent_LR_mem_one_iff
import Theorems.hex_c6.hex_58.Thm_Formalism_CohomologicalDescent_LR_mem_wt
import Theorems.hex_f0.hex_b5.Thm_Formalism_CohomologicalDescent_LR_resInj
import Theorems.hex_91.hex_46.Thm_Formalism_CohomologicalDescent_LR_res_applyWord
import Theorems.hex_e6.hex_cc.Thm_Formalism_CohomologicalDescent_LR_res_eval_id
import Theorems.hex_7d.hex_93.Thm_Formalism_CohomologicalDescent_LR_res_mem
import Theorems.hex_0f.hex_ea.Thm_Formalism_CohomologicalDescent_LR_res_rowHom
import Theorems.hex_84.hex_bf.Thm_Formalism_CohomologicalDescent_LR_wt_extract
import Theorems.hex_c6.hex_1a.Thm_Formalism_CohomologicalDescent_LR_xiOf_depth2
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
open MvPolynomial
noncomputable section
namespace Formalism.CohomologicalDescent.LR
open Formalism.GradedWeylDivisibility
end Formalism.CohomologicalDescent.LR
end
end
section
open MvPolynomial
noncomputable section
namespace Formalism.CohomologicalDescent.LR
open Formalism.GradedWeylDivisibility Formalism.CohomologicalDescent.Symmetrization Formalism.CohomologicalDescent.BinaryFormsExample
end Formalism.CohomologicalDescent.LR
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.LR
open Formalism.GradedWeylDivisibility Formalism.CohomologicalDescent.Symmetrization Formalism.CohomologicalDescent.BinaryFormsExample
theorem solution (hC : CoeffWord) (l : ℕ) (hl : l.Prime) (p q w : ℕ) (lam2 : Fin q → ℕ) (ha : Antitone lam2)
    (hb : ∀ b, lam2 b ≤ w) (ξ : Fin (p + q) → ℤ) (i' : ℤ) (eL : ℕ)
    (heL : ∀ μ2 : Fin q → ℕ, LD.depth2 ξ (LD.blockWt p q w lam2) (LD.blockWt p q w μ2) ≤ i' →
      LD.ExpLe l q lam2 μ2 eL) :
    ∀ κ, xiOf ξ (lamOf p q w lam2 - κ) ≤ i' →
      ∀ u ∈ NablaL (rationalBlockModuleSetting p q w lam2) (formB p q w lam2) (DelLR l hl p q w lam2),
      ((u : VQ p q w lam2)) ∈ (rationalBlockModuleSetting p q w lam2).wt κ → ((l : Zl l) ^ eL) • u ∈ DelLR l hl p q w lam2 := by
  intro κ hκ u hu hwt
  have hanti := LD.ld_blockWt_anti p q w lam2 ha hb
  by_cases hu0 : u = 0
  · rw [hu0, smul_zero]; exact Submodule.zero_mem _
  have hu0' : (u : VQ p q w lam2) ≠ 0 := fun h => hu0 (Subtype.ext h)
  obtain ⟨μN, hμN, rfl⟩ := wt_extract p q w lam2 _ hu0' κ hwt
  have huW : (u : VQ p q w lam2) ∈ W0 p q w lam2 := u.2
  have hfirst : ∀ α : Fin p, μN (Fin.castAdd q α) = w := by
    intro α
    have h1 := ((mem_orthogonal_frame_iff p q w lam2 _).1 huW).2 α α
    have h2 := ((mem_wt p q w lam2 _ _).1 hwt) (Sum.inl α)
    rw [if_pos rfl, h2] at h1
    have h3 := smul_left_injective ℚ hu0' h1
    exact_mod_cast h3
  let μ2 : Fin q → ℕ := fun b => μN (Fin.natAdd p b)
  have hblock : LD.blockWt p q w μ2 = μN := by
    funext a
    refine Fin.addCases (fun α => ?_) (fun b => ?_) a
    · rw [LD.blockWt, Fin.append_left, hfirst]
    · rw [LD.blockWt, Fin.append_right]
  have hd : LD.depth2 ξ (LD.blockWt p q w lam2) (LD.blockWt p q w μ2) ≤ i' := by
    rw [hblock]
    calc LD.depth2 ξ (LD.blockWt p q w lam2) μN = _ := (xiOf_depth2 ξ (LD.blockWt p q w lam2) μN).symm
      _ ≤ i' := hκ
  set f : MvPolynomial (Fin (p + q) × Fin (p + q)) ℚ :=
    ((u : VQ p q w lam2) : MvPolynomial (Fin (p + q) × Fin (p + q)) ℚ) with hf
  have hfN : f ∈ dualWeyl ℚ (p + q) (p + q) (LD.blockWt p q w lam2) := (u : VQ p q w lam2).2
  have hg := res_mem ℚ p q w lam2 f hfN
  have hω : ∀ ω : List (Fin q × Fin q × ℕ), eval (idFrame ℚ q q) (applyWord ℚ ω (res ℚ p q f)) ∈ Zl l := by
    intro ω
    obtain ⟨y, hy⟩ := levZ_sub p q w lam2 ha hb _ (Submodule.subset_span ⟨transposeWord ω, rfl⟩)
    have hyD : y ∈ DelLR l hl p q w lam2 := le_locSpan _ _ _ ((mem_MW p q w lam2 y).2 (by
      rw [hy]; exact Submodule.subset_span ⟨transposeWord ω, rfl⟩))
    have h1 := hu y hyD
    rw [mem_one_iff] at h1
    have e1 : (formB p q w lam2).restrict (rationalBlockModuleSetting p q w lam2).W u y =
        formB p q w lam2 (u : VQ p q w lam2) (y : VQ p q w lam2) := rfl
    rw [e1, formB_apply, hy, fock_word _ _ hanti _ hfN, lrj_transpose_lift,
      mul_div_assoc, div_self (ne_of_gt (hw_norm_pos _)), mul_one, ← res_eval_id ℚ p q, res_applyWord] at h1
    exact h1
  obtain ⟨m, hm, g', hg', hmg⟩ := dual_int_loc hC lower_triangular_integral l hl q lam2 _ hg hω
  have hg'h : IsWeightedHomogeneous (rowW q q) g' μ2 :=
    lrj_hom_of_smul _ g' _ m μ2 (res_rowHom ℚ p q μN f hμN) (by rw [hmg, lrc_intQ_apply])
  obtain ⟨m', hm', hy'⟩ := heL μ2 hd g' ⟨hg', hg'h⟩
  obtain ⟨d, hdL, hdres⟩ := liftWeyl p q w lam2 ha hb _ hy'
  obtain ⟨yd, hyd⟩ := levZ_sub p q w lam2 ha hb d hdL
  set c : ℤ := m' * (l : ℤ) ^ eL * m with hc
  let zW : (rationalBlockModuleSetting p q w lam2).W := (c : ℚ) • u - yd
  have hz : (zW : VQ p q w lam2) = 0 := by
    refine resInj p q w lam2 ha hb _ zW.2 ?_
    show res ℚ p q ((((c : ℚ) • u - yd : (rationalBlockModuleSetting p q w lam2).W) : VQ p q w lam2) : MvPolynomial _ ℚ) = 0
    simp only [Submodule.coe_sub, Submodule.coe_smul, map_sub, map_smul]
    rw [hyd, hdres, map_zsmul, ← hmg, ← Int.cast_smul_eq_zsmul ℚ, smul_smul, sub_eq_zero, hc]
    congr 1
    push_cast
    ring
  have hz2 : zW = 0 := Subtype.ext hz
  have hcu : (c : ℚ) • u = yd := sub_eq_zero.mp hz2
  rw [DelLR, mem_locSpan]
  refine ⟨m' * m, ?_, ?_⟩
  · intro h
    rcases (Nat.prime_iff_prime_int.mp hl).dvd_or_dvd h with h | h
    · exact hm' h
    · exact hm h
  · rw [← Int.cast_smul_eq_zsmul ℚ, lrc_smul_def, smul_smul]
    have hsc : ((m' * m : ℤ) : ℚ) * (((l : Zl l) ^ eL : Zl l) : ℚ) = (c : ℚ) := by
      simp [hc]
      ring
    rw [hsc, hcu]
    exact (mem_MW p q w lam2 yd).2 (by rw [hyd]; exact hdL)
