-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.JCTx5.frame_lift
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T03:13:31.743737+00:00
-- url     : https://prove2.me/submissions/a94a1029-97f6-4630-bb9d-9a00ad938b79

import Definitions.hex_9a.hex_d8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InvariantOperatorUnderJacquet
import Definitions.hex_da.hex_6c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelsOfBuiltSetting
import Definitions.hex_f5.hex_bc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QNFAsm
import Definitions.hex_8b.hex_5d.Def_Formalism_HermitianCurvature_StatementJCT
import Definitions.hex_4f.hex_1a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelImageArithmetic_GlevImageOf
import Definitions.hex_d0.hex_2f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelLiftBasics_LevelGroupUnitaryHermitian
import Definitions.hex_83.hex_2b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelTransfer_SecondCapelliMinorLevel
import Mathlib.Tactic
set_option maxHeartbeats 1000000

section
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.JCTx5 Matrix

theorem aux_cont_iota (k i r' : ℕ) : Continuous fun g : Matrix (Fin (2 * r' + k + 1)) (Fin (2 * r' + k + 1)) ℂ => ιLev k i r' g := by
  refine continuous_matrix (fun p q => ?_)
  unfold ιLev
  split_ifs
  all_goals first
    | exact continuous_const
    | exact continuous_id.matrix_elem _ _
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.JCTx5
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k i r' : ℕ}
variable {Wp : Type*} [NormedAddCommGroup Wp] [NormedSpace ℂ Wp]
theorem _root_.solution {m : ℕ} (z : Fin (2 * r' + k + 1) → ℂ) (Bs : Fin m → Fin (2 * r' + k + 1) → ℂ)
    (h : IsFrameOf k r' [z] Bs) : IsFrameOf k (i + r') [liftVec k i r' z] (fun c => liftVec k i r' (Bs c))  := by
  have key : ∀ v w : Fin (2 * r' + k + 1) → ℂ,
      herm (Hpk k (i + r')) (liftVec k i r' v) (liftVec k i r' w) = herm (Hpk k r') v w := by
    intro v w
    have supp : ∀ (u : Fin (2 * r' + k + 1) → ℂ) (p : Fin (2 * (i + r') + k + 1)), p ∉ Finset.univ.image (levPos k i r') → liftVec k i r' u p = 0 := by
      intro u p hp
      unfold liftVec
      rw [dif_neg]
      intro hh
      refine hp (Finset.mem_image.2 ⟨⟨p.val - i, by omega⟩, Finset.mem_univ _, ?_⟩)
      refine Fin.ext ?_
      show p.val - i + i = p.val
      omega
    have val : ∀ (u : Fin (2 * r' + k + 1) → ℂ) (a : Fin (2 * r' + k + 1)), liftVec k i r' u (levPos k i r' a) = u a := by
      intro u a
      have ha := a.isLt
      unfold liftVec
      have h : i ≤ (levPos k i r' a).val ∧ (levPos k i r' a).val < 2 * r' + k + 1 + i := by
        show i ≤ a.val + i ∧ a.val + i < 2 * r' + k + 1 + i; omega
      rw [dif_pos h]
      congr 1
      refine Fin.ext ?_
      show a.val + i - i = a.val
      omega
    have inj : Set.InjOn (levPos k i r') (Finset.univ : Finset (Fin (2 * r' + k + 1))) := by
      intro a _ b _ h
      have := congrArg Fin.val h
      change a.val + i = b.val + i at this
      exact Fin.ext (by omega)
    have red : ∀ f : Fin (2 * (i + r') + k + 1) → ℂ, (∀ p, p ∉ Finset.univ.image (levPos k i r') → f p = 0) →
        ∑ p, f p = ∑ a, f (levPos k i r' a) := by
      intro f hf
      rw [← Finset.sum_image inj]
      exact (Finset.sum_subset (Finset.subset_univ _) (fun p _ hp => hf p hp)).symm
    have HH : ∀ a b : Fin (2 * r' + k + 1), Hpk k (i + r') (levPos k i r' a) (levPos k i r' b) = Hpk k r' a b := by
      intro a b
      have ha := a.isLt
      have hb := b.isLt
      have va : (levPos k i r' a).val = a.val + i := rfl
      have vb : (levPos k i r' b).val = b.val + i := rfl
      have e : (levPos k i r' a = levPos k i r' b) ↔ a = b := by
        constructor
        · intro h; exact inj (Finset.mem_coe.2 (Finset.mem_univ a)) (Finset.mem_coe.2 (Finset.mem_univ b)) h
        · intro h; rw [h]
      unfold Hpk
      beta_reduce
      simp only [va, vb, e]
      have c1 : (a.val + i < i + r' ∧ a.val + i + (b.val + i) = 2 * (i + r') + k) ↔ (a.val < r' ∧ a.val + b.val = 2 * r' + k) := by omega
      have c2 : (b.val + i < i + r' ∧ a.val + i + (b.val + i) = 2 * (i + r') + k) ↔ (b.val < r' ∧ a.val + b.val = 2 * r' + k) := by omega
      have c3 : (i + r' ≤ a.val + i ∧ a.val + i ≤ i + r' + k ∧ a = b) ↔ (r' ≤ a.val ∧ a.val ≤ r' + k ∧ a = b) := by
        constructor
        · rintro ⟨x, y, z⟩; exact ⟨by omega, by omega, z⟩
        · rintro ⟨x, y, z⟩; exact ⟨by omega, by omega, z⟩
      have c4 : (a.val + i = i + r' + k) ↔ (a.val = r' + k) := by omega
      simp only [c1, c2, c3, c4]
    unfold herm dotProduct Matrix.mulVec dotProduct
    rw [red]
    · refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [Pi.star_apply, Pi.star_apply, val]
      congr 1
      rw [red]
      · refine Finset.sum_congr rfl (fun b _ => ?_)
        beta_reduce
        rw [HH, val]
      · intro p hp
        rw [supp v p hp, mul_zero]
    · intro p hp
      rw [Pi.star_apply, supp w p hp, star_zero, zero_mul]
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun a idx hidx => ?_, fun a b => ?_, fun a v hv => ?_⟩
  · change liftVec k i r' (Bs a) idx = 0
    unfold liftVec
    split_ifs with hh
    · refine h1 a _ ?_
      show idx.val - i < r' ∨ r' + k < idx.val - i
      omega
    · rfl
  · rw [key]; exact h2 a b
  · rw [List.mem_singleton] at hv
    subst hv
    rw [key]
    exact h3 a z (List.mem_singleton_self z)

