-- Prove2me | solution 1 for PositivityTheory.Xgn.KernelLatticeBaseChange.mem_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:34:36.508289+00:00
-- url     : https://prove2.me/submissions/b8ac88d7-445a-4329-8da8-97117db6f70f

import Mathlib
import Definitions.hex_4b.hex_5f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LieLatticeData
import Definitions.hex_3b.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LocallyFreeFiniteProjectiveBaseChange
import Definitions.hex_57.hex_ec.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_KernelLatticeBaseChange
import Theorems.hex_5a.hex_13.Thm_PositivityTheory_Xgn_KernelLatticeBaseChange_mem_van
import Theorems.hex_1f.hex_dc.Thm_PositivityTheory_Xgn_KernelLatticeBaseChange_mem_char

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar.Num
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.KernelLatticeBaseChange
variable {Ω C : Type} [Field Ω] [Field C] [Algebra Ω C]
variable {F : Type} [Zero F] {n : ℕ}
variable {Sg : Type} {r s : Sg → ℕ}
namespace PositivityTheory.Xgn.KernelLatticeBaseChange
theorem _root_.solution [One F] (D : LieLatticeData Ω F n Sg r s) (τ : Sg) {χ : F → Ω} (h1 : χ 1 = 1) (i : Fin n)
    (c : Ω) (m : Fin (r τ) → Ω) :
    (c, m) ∈ D.stepGraph τ χ i ↔
      ∃ g, (g, m) ∈ D.Th τ ∧ g ∈ charSub χ i ∧ g (Pi.single i 1) = c := by
  have he : ∀ j : Fin n, (i : ℕ) + 1 ≤ (j : ℕ) → (Pi.single i 1 : Fin n → F) j = 0 := by
    intro j hj
    rw [Pi.single_eq_of_ne]
    rintro rfl
    omega
  have hev : ∀ (d : Ω) (g : (Fin n → F) → Ω),
      d • (fun x : Fin n → F => χ (x i)) - g ∈ vanSub Ω F n ((i : ℕ) + 1) → g (Pi.single i 1) = d := by
    intro d g h
    have := mem_van.1 h _ he
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.single_eq_same, h1, smul_eq_mul, mul_one] at this
    exact (sub_eq_zero.1 this).symm
  have h0 : (c, m) ∈ D.stepGraph τ χ i ↔ (c • (fun x : Fin n → F => χ (x i)), m) ∈
      D.Th τ ⊔ (vanSub Ω F n ((i : ℕ) + 1)).toAddSubgroup.prod ⊥ := Iff.rfl
  rw [h0, AddSubgroup.mem_sup]
  constructor
  · rintro ⟨⟨g, m'⟩, hy, ⟨u, z⟩, ⟨hu, hz⟩, h⟩
    have hz' : z = 0 := hz
    subst hz'
    simp only [Prod.mk_add_mk, add_zero, Prod.mk.injEq] at h
    obtain ⟨h, rfl⟩ := h
    have hv : c • (fun x : Fin n → F => χ (x i)) - g ∈ vanSub Ω F n ((i : ℕ) + 1) := by
      rw [← h, add_sub_cancel_left]
      exact hu
    exact ⟨g, hy, mem_char.2 ⟨c, hv⟩, hev _ _ hv⟩
  · rintro ⟨g, hy, hg, hc⟩
    obtain ⟨d, hd⟩ := mem_char.1 hg
    obtain rfl : d = c := (hev _ _ hd).symm.trans hc
    exact ⟨(g, m), hy, (_, 0), ⟨hd, AddSubgroup.zero_mem _⟩, by simp⟩
end PositivityTheory.Xgn.KernelLatticeBaseChange
