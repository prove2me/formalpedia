-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_LowerBoundFree_BlocksLeadSandwich_proof_e1ce3b03fbca
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:43:24.706284+00:00
-- url     : https://prove2.me/submissions/5929f147-3322-4fe8-bbbf-a8bfe109f2ed

import Mathlib
import Definitions.hex_12.hex_6f.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsBlocksLeadSandwich
import Definitions.hex_ae.hex_77.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsEventualPolyLine
import Definitions.hex_bd.hex_8c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPolySandwich
import Definitions.hex_ac.hex_7e.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PBlocksLeadSandwich
import Theorems.hex_83.hex_d0.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_LowerBoundFree_BlocksLeadSandwich_eval_lineRestr_db99c9d069c3
import Theorems.hex_56.hex_48.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_LowerBoundFree_BlocksLeadSandwich_eq_map_of_eval_nat_4c8f9a8262fe

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.LowerBoundFree
open MvPolynomial GroundTheory.Heights₂.Heights.NumbersDVR
noncomputable section
open BlocksLeadSandwich
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.LowerBoundFree
namespace BlocksLeadSandwich
theorem _root_.solution (hLine : GroundTheory.Heights₂.Heights.HilbertSamuel.EventualPolyLine.Statement)
    (hSand : GroundTheory.Heights₂.Heights.HilbertSamuel.PolySandwich.Statement) : BlocksLeadSandwich.Statement := by
  intro K L _ _ n a₀ f g p p' hp hp' hf hg hsand a ha
  classical
  have haq : ∀ k, (((a k).toNat : ℕ) : ℚ) = (a k : ℚ) := fun k => by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (by linarith [ha k])]
  set Q := lineRestr p (fun k => (a k : ℚ)) (fun _ => (a₀ : ℚ)) with hQ
  set Q' := lineRestr p' (fun x => ((Sum.elim a (0 : L → ℤ) x : ℤ) : ℚ)) (fun _ => (a₀ : ℚ)) with hQ'

  have hF : ∀ t : ℕ, (f (fun k => ((t * (a k).toNat + a₀ : ℕ) : ℤ)) : ℚ) = Q.eval (t : ℚ) := by
    intro t
    rw [hf _ (fun k => Nat.le_add_left _ _), hQ, eval_lineRestr]
    refine congrArg (fun x => MvPolynomial.eval x _) (funext fun k => ?_)
    push_cast
    rw [haq]
    ring
  have hG : ∀ t : ℕ, (g (Sum.elim (fun k => ((t * (a k).toNat + a₀ : ℕ) : ℤ)) fun _ => ((a₀ : ℕ) : ℤ)) : ℚ) =
      Q'.eval (t : ℚ) := by
    intro t
    have h1 := hg (Sum.elim (fun k => t * (a k).toNat + a₀) fun _ => a₀)
      (by intro x; cases x <;> simp)
    have h2 : (Sum.elim (fun k => ((t * (a k).toNat + a₀ : ℕ) : ℤ)) fun _ => ((a₀ : ℕ) : ℤ)) =
        fun x => (((Sum.elim (fun k => t * (a k).toNat + a₀) fun _ => a₀ : K ⊕ L → ℕ) x : ℕ) : ℤ) := by
      funext x; cases x <;> rfl
    rw [h2, h1, hQ', eval_lineRestr]
    refine congrArg (fun x => MvPolynomial.eval x _) (funext fun x => ?_)
    cases x with
    | inl k => simp only [Sum.elim_inl]; push_cast; rw [haq]; ring
    | inr l => simp

  obtain ⟨c, hc⟩ := hsand fun _ => a₀
  have hsq : ∀ t : ℕ, Q.eval (t : ℚ) ≤ Q'.eval (t : ℚ) ∧ Q'.eval (t : ℚ) ≤ Q.eval ((t : ℚ) + c) := by
    intro t
    have hδ : ∀ k, c ≤ c * (a k).toNat := fun k => by
      have : 1 ≤ (a k).toNat := by have := ha k; omega
      nlinarith
    obtain ⟨h1, h2⟩ := hc (fun k => t * (a k).toNat + a₀) (fun k => c * (a k).toNat) hδ
    have h3 : (fun k => (((t * (a k).toNat + a₀) + c * (a k).toNat : ℕ) : ℤ)) =
        fun k => (((t + c) * (a k).toNat + a₀ : ℕ) : ℤ) := by
      funext k; push_cast; ring
    rw [h3] at h2
    have e1 := hF t
    have e2 := hG t
    have e3 := hF (t + c)
    push_cast at e3
    rw [← e1, ← e2, ← e3]
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

  obtain ⟨r, hrdeg, hrc, hr⟩ := hLine K n f p a₀ a (fun _ => (a₀ : ℤ)) hp hf
  obtain ⟨r', hr'deg, hr'c, hr'⟩ := hLine (K ⊕ L) n g p' a₀ (Sum.elim a 0) (fun _ => (a₀ : ℤ)) hp' hg
  have hrQ : r = Q.map (algebraMap ℚ ℝ) := by
    refine eq_map_of_eval_nat fun t => ?_
    rw [← hr t, hQ, eval_lineRestr]
    refine congrArg (fun x => ((MvPolynomial.eval x _ : ℚ) : ℝ)) (funext fun k => ?_)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    push_cast
    ring
  have hr'Q : r' = Q'.map (algebraMap ℚ ℝ) := by
    refine eq_map_of_eval_nat fun t => ?_
    rw [← hr' t, hQ', eval_lineRestr]
    refine congrArg (fun x => ((MvPolynomial.eval x _ : ℚ) : ℝ)) (funext fun x => ?_)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    push_cast
    ring
  have hQ'deg : Q'.natDegree ≤ n := by
    rw [hr'Q, Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ ℝ).injective] at hr'deg
    exact hr'deg
  obtain ⟨-, hcoeff⟩ := hSand n c Q Q' hQ'deg (Filter.Eventually.of_forall hsq)
  have hfac : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have key : (eventualValue (mixedDiff (fun _ : Fin n => Sum.elim a (0 : L → ℤ)) g) : ℝ) / n.factorial =
      (eventualValue (mixedDiff (fun _ : Fin n => a) f) : ℝ) / n.factorial := by
    rw [← hrc, ← hr'c, hrQ, hr'Q, Polynomial.coeff_map, Polynomial.coeff_map, hcoeff]
  rw [div_left_inj' hfac] at key
  exact_mod_cast key
end BlocksLeadSandwich
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.LowerBoundFree
