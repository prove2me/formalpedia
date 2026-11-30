-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC.PR.TW.z_main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T08:28:45.515171+00:00
-- url     : https://prove2.me/submissions/e5e06e6c-d282-4f27-81d5-8926ae5e6487

import Definitions.hex_2b.hex_88.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAPRTWNeAlgSt
import Definitions.hex_aa.hex_50.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IrreducibleCapelliModules
import Definitions.hex_5a.hex_a8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreKLExistsOfAlg
import Definitions.hex_31.hex_95.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAPRTWNeAlg
import Theorems.hex_e1.hex_5f.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_Core_TC_PR_TW_cpol_down_self
import Theorems.hex_56.hex_40.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_Core_TC_PR_TW_cpol_down_other
import Theorems.hex_4c.hex_eb.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_Core_TC_PR_TW_erase_ne_zero
import Theorems.hex_15.hex_85.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_sgn_mul
import Theorems.hex_62.hex_16.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_map_sum
import Theorems.hex_f4.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_map_zero
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_0f.hex_ea.Thm_Formalism_FourierDecayAlt_P_border_first
import Theorems.hex_40.hex_a6.Thm_Formalism_FourierDecayAlt_P_submodule_relations
import Theorems.hex_10.hex_c5.Thm_Formalism_FourierDecayAlt_P_vector_descent
import Theorems.hex_c2.hex_a2.Thm_Formalism_FourierDecayAlt_Qr_mem_CapSp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.SSn Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC.PR Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC.PR.TW
open Formalism.REAL Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Qr Formalism.FourierDecayAlt.P
variable {V : Type} [AddCommGroup V] [Module ℂ V]
namespace Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC.PR.TW
theorem _root_.solution (n : ℕ) (E : Fin (n + 1) → Fin (n + 1) → Module.End ℂ V) (l : Fin (n + 1) → ℂ) (hE : GlRel E)
    (hcap : ∀ (w : ℂ) (v : V), qdet E w v = cpol l w • v) (p : Fin n → ℂ) (hp : Function.Injective p) (i : Fin n)
    (hl : ∀ j, p i - 1 ≠ l j) (v : V) (hv : v ∈ CapSp (subA E) p) :
    (∀ x, qdet (subA E) (-p i) (yK E x v) ∈ CapSp (subA E) (Function.update p i (p i - 1))) ∧
      ∃ t : ℂ, t ≠ 0 ∧ ∑ x, etaK E x (qdet (subA E) (-p i) (yK E x v)) = t • v := by
  obtain ⟨hsGl, -, hsVec, -, hyc, -⟩ := Formalism.FourierDecayAlt.P.submodule_relations (Module.End ℂ V) n E hE
  obtain ⟨Φ, hsum, hmemΦ, hrelΦ⟩ :=
    Formalism.FourierDecayAlt.P.vector_descent V n (subA E) (yK E) hsGl hsVec hyc p hp v hv

  have hΦq : ∀ j x, qdet (subA E) (-p i) (Φ j x) =
      if j = i then cpol (Function.update p i (p i - 1)) (-p i) • Φ i x else 0 := by
    intro j x
    rw [(mem_CapSp.mp (hmemΦ j x)) (-p i)]
    split_ifs with hji
    · subst hji
      rfl
    · rw [cpol_down_other p i j hji, zero_smul]
  have hqy : ∀ x, qdet (subA E) (-p i) (yK E x v) =
      cpol (Function.update p i (p i - 1)) (-p i) • Φ i x := by
    intro x
    rw [← hsum x, map_sum, Finset.sum_congr rfl (fun j _ => hΦq j x), Finset.sum_ite_eq']
    simp
  refine ⟨fun x => ?_, ?_⟩
  · rw [hqy x]
    exact Submodule.smul_mem _ _ (hmemΦ i x)
  · set P := ∏ k ∈ Finset.univ.erase i, (-p i + p k) with hPdef
    have hpart : ∀ w : Fin n, ∑ x : Fin n, ((-1 : ℂ) ^ ((w : ℕ) + (x : ℕ))) •
        qminor (subA E) (skip1 w) (skip1 x) (-p i - 1) (yK E x v) = P • Φ i w := by
      intro w
      have e1 : ∀ x, yK E x v = ∑ j, Φ j x := fun x => (hsum x).symm
      simp only [e1, map_sum, Finset.smul_sum]
      rw [Finset.sum_comm]
      simp only [hrelΦ]
      rw [Finset.sum_eq_single i]
      · intro j _ hji
        rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hji, Finset.mem_univ i⟩) (by ring),
          zero_smul]
      · intro h
        exact absurd (Finset.mem_univ i) h
    have hS : (∑ w : Fin n, ∑ x : Fin n, ((((-1 : ℤ) ^ ((w : ℕ) + (x : ℕ)) : ℤ) : Module.End ℂ V) *
        (etaK E w * qminor (subA E) (skip1 w) (skip1 x) (-p i - 1) * yK E x))) v =
        P • ∑ w, etaK E w (Φ i w) := by
      simp only [Formalism.FourierDecayAlt.P.CapelliAbstractCharacter.sgn_mul, LinearMap.sum_apply, LinearMap.smul_apply,
        Module.End.mul_apply]
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [← map_smul (etaK E w) P (Φ i w), ← hpart w, map_sum]
      simp only [map_smul]

    have hBF := congrArg (fun T : Module.End ℂ V => T v)
      (Formalism.FourierDecayAlt.P.border_first (Module.End ℂ V) n E hE (1 - p i))
    have h1 : (1 - p i - 1 : ℂ) = -p i := by ring
    have h2 : (1 - p i - 2 : ℂ) = -p i - 1 := by ring
    simp only [h1, h2, LinearMap.sub_apply, Module.End.mul_apply] at hBF
    have hcp : cpol p (-p i) = 0 := Finset.prod_eq_zero (Finset.mem_univ i) (by ring)
    rw [hS, hcap, (mem_CapSp.mp hv) (-p i), hcp, zero_smul, map_zero, zero_sub] at hBF
    have hP : P ≠ 0 := erase_ne_zero p hp i
    have hcl : cpol l (1 - p i) ≠ 0 := by
      unfold cpol
      rw [Finset.prod_ne_zero_iff]
      intro j _ h
      exact hl j (by linear_combination -h)
    have hci := cpol_down_self p hp i
    have hE2 : ∑ w, etaK E w (Φ i w) = -(P⁻¹ * cpol l (1 - p i)) • v := by
      calc ∑ w, etaK E w (Φ i w) = P⁻¹ • (P • ∑ w, etaK E w (Φ i w)) := by
            rw [smul_smul, inv_mul_cancel₀ hP, one_smul]
        _ = P⁻¹ • -(cpol l (1 - p i) • v) := by rw [hBF, neg_neg]
        _ = -(P⁻¹ * cpol l (1 - p i)) • v := by rw [smul_neg, smul_smul, neg_smul]
    refine ⟨-(cpol (Function.update p i (p i - 1)) (-p i) * (P⁻¹ * cpol l (1 - p i))), ?_, ?_⟩
    · exact neg_ne_zero.mpr (mul_ne_zero hci (mul_ne_zero (inv_ne_zero hP) hcl))
    · simp only [hqy, map_smul]
      rw [← Finset.smul_sum, hE2, smul_smul, mul_neg, neg_smul]
end Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC.PR.TW
