-- Prove2me | solution 1 for CompanionTheory.Zuck.cMT_hom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T15:13:40.584385+00:00
-- url     : https://prove2.me/submissions/6db52269-2952-42cb-86d5-f0c38c741ce5

import Definitions.hex_6e.hex_9d.Def_CompanionTheory_AutomorphicTheory_ZuckermanCommutation_ZuckermanFunctors_MultOne
import Definitions.hex_4e.hex_bc.Def_CompanionTheory_AutomorphicTheory_ZuckermanCommutation_ZuckermanFunctors_AdjFromApply
import Theorems.hex_30.hex_b6.Thm_CompanionTheory_Zuck_cMT_mul
import Theorems.hex_ec.hex_b1.Thm_CompanionTheory_D_Upq_Sm_IsSm_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open Matrix Finset
open scoped Kronecker
noncomputable section
namespace CompanionTheory.Zuck
open BranchingSupport Formalism.FourierDecayAlt.ThreeDimData
variable {k r : ℕ}
private theorem hpk_apply_lemma (k r : ℕ) (i l : Fin (2 * r + k + 1)) :
    Formalism.QuantumDeterminants.Hpk k r i l = if (l : ℕ) = (if (i : ℕ) < r ∨ r + k < i then 2 * r + k - i else i) then
      (if (i : ℕ) = r + k then -1 else 1) else 0 := by
  have hi := i.2
  have hl := l.2
  simp only [Formalism.QuantumDeterminants.Hpk]
  split_ifs <;> (try simp only [Fin.ext_iff] at *) <;> first | rfl | omega | norm_num
private theorem hpk_mul_self_lemma_2 (k r : ℕ) : Formalism.QuantumDeterminants.Hpk k r * Formalism.QuantumDeterminants.Hpk k r = 1 := by
  ext i j
  have hi := i.2
  have hj := j.2
  rw [Matrix.mul_apply]
  simp only [hpk_apply_lemma]
  rw [Finset.sum_eq_single ⟨if (i : ℕ) < r ∨ r + k < i then 2 * r + k - i else i, by split_ifs <;> omega⟩]
  · simp only [Matrix.one_apply, Fin.ext_iff]
    split_ifs <;> first | rfl | omega | norm_num
  · intro l _ hl
    rw [if_neg (fun h => hl (Fin.ext h)), zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h
private theorem isUnit_det_lemma_3 {k r : ℕ} {g : Formalism.FourierDecayAlt.ThreeDimData.Mx k r} (hg : g ∈ BranchingSupport.GG k r) : IsUnit g.det := by
  have hH : (Formalism.QuantumDeterminants.Hpk k r).det ≠ 0 := by
    intro h0
    have h1 := congrArg Matrix.det (hpk_mul_self_lemma_2 k r)
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at h1
    exact zero_ne_one h1
  have hg' : g.conjTranspose * Formalism.QuantumDeterminants.Hpk k r * g = Formalism.QuantumDeterminants.Hpk k r := hg
  rw [isUnit_iff_ne_zero]
  intro h0
  apply hH
  rw [← hg', Matrix.det_mul, h0, mul_zero]
section
variable {n : ℕ} {V V' : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
end
end CompanionTheory.Zuck
end
end

set_option autoImplicit false
open Matrix Finset
open scoped Kronecker
noncomputable section
open CompanionTheory CompanionTheory.Zuck
open BranchingSupport Formalism.FourierDecayAlt.ThreeDimData
variable {k r : ℕ}
namespace CompanionTheory.Zuck
theorem _root_.solution (hM : MatHom) (b : Bool) (B : URep k r) :
    IsHom (one B) ((vr k r b).tens (vr k r (!b)), B) (mAct (cM _)ᵀ) := by
  refine hM k r (triv k r) ((vr k r b).tens (vr k r (!b))) B (cM _)ᵀ (fun g hg => ?_)
  have hinv : g * g⁻¹ = 1 := Matrix.mul_nonsing_inv g (isUnit_det_lemma_3 hg)
  have hAB : (vr k r b).ρ g * ((vr k r (!b)).ρ g)ᵀ = 1 := by
    cases b <;> simp [vr, BranchingSupport.dualM, hinv, ← Matrix.transpose_mul]
  exact cMT_mul hAB
end CompanionTheory.Zuck
