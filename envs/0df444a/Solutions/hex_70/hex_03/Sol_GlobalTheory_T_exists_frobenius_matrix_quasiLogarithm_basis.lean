-- Prove2me | solution 1 for GlobalTheory.T.exists_frobenius_matrix_quasiLogarithm_basis
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T17:23:30.884092+00:00
-- url     : https://prove2.me/submissions/1634011c-267a-43bc-a0a9-c6bbfda62681

import Mathlib
import Definitions.hex_19.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFrobeniusMatrixQuasiLogarithmBasis
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_b4.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFrobeniusMatrixQuasiLogarithmBasisStatement
import Theorems.hex_22.hex_18.Thm_GlobalTheory_QLog_comb_mul
import Theorems.hex_eb.hex_14.Thm_GlobalTheory_QLog_in_mono
import Theorems.hex_ee.hex_1b.Thm_GlobalTheory_QLog_in_span_smul
import Theorems.hex_71.hex_1b.Thm_GlobalTheory_QLog_ql_div
import Theorems.hex_54.hex_38.Thm_GlobalTheory_T_quasi_log_lift_pdiv_group_frame
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
set_option autoImplicit false
noncomputable section
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
namespace GlobalTheory.QLog
theorem exists_frob_matrix : ∀ (p : ℕ) [Fact p.Prime] (C : Type) [Field C] [IsAlgClosed C] [CharZero C] (v : Valuation C NNReal) (O : Type) [CommRing O] [Algebra O C] [Fact ¬IsUnit (p : O)] [IsAdicComplete (Ideal.span {(p : O)}) O] [IsDomain O], v.Integers O → ∀ (ε : PreTilt O p) (hε : IsPrimitiveSystem ε), ∀ F : BFrame ε, ∀ (G : PDivGroup p O) (d : ℕ) (c : QLog.Chart G d) (μ' : Fin d → MvPowerSeries (Fin d ⊕ Fin d) F.B), IsLift F.θ μ' → (∀ i, map F.θ (μ' i) = c.μ i) → ∀ (k : ℕ) (e : Fin d ⊕ Fin k → MvPowerSeries (Fin d) F.Q), IsBasis μ' e → IsAdapted F.θ μ' e → ∃ U : Matrix (Fin d ⊕ Fin k) (Fin d ⊕ Fin k) F.B, ∀ i, In (⊤ : Ideal F.B) (frob p F.s (e i) - comb (fun l => (U * blk d k (p : F.B) 1) l i) e) ∧ ∀ i', i = Sum.inl i' → In (Ideal.span {(p : F.B)}) (frob p F.s (e i) - comb (fun l => (U * blk d k (p : F.B) 1) l i) e) := by
  intro p _ C _ _ _ v O _ _ _ _ _ hv ε hε F G d c μ' hL hm k e hB hA
  have key := fun f hf => GlobalTheory.T.quasi_log_lift_pdiv_group_frame p C v O hv ε hε F G d c μ' hL hm f hf
  obtain ⟨u, hu⟩ := F.frame.unit_p
  set pinv : F.Q := ((u⁻¹ : F.Qˣ) : F.Q) with hpinv
  have hpB : (p : F.Q) = algebraMap F.B F.Q (p : F.B) := (map_natCast _ _).symm
  have hc : pinv * algebraMap F.B F.Q (p : F.B) = 1 := by
    rw [← hpB, ← hu, hpinv, Units.inv_mul]
  have hc' : algebraMap F.B F.Q (p : F.B) * pinv = 1 := by rw [mul_comm, hc]
  have h1 : ∀ i', ∃ b : Fin d ⊕ Fin k → F.B,
      In (⊤ : Ideal F.B) (pinv • frob p F.s (e (Sum.inl i')) - comb b e) := fun i' =>
    (hB.2 _ (ql_div (p : F.B) hc hL.const
      ((key _ (hB.1 _)).2 (hA i').1))).exists
  have h2 : ∀ j, ∃ b : Fin d ⊕ Fin k → F.B,
      In (⊤ : Ideal F.B) (frob p F.s (e (Sum.inr j)) - comb b e) := fun j =>
    (hB.2 _ (key _ (hB.1 _)).1).exists
  choose b1 hb1 using h1
  choose b2 hb2 using h2
  refine ⟨Matrix.of fun l i => Sum.elim (fun i' => b1 i' l) (fun j => b2 j l) i, ?_⟩
  intro i
  rcases i with i' | j
  · have hcol : (fun l => ((Matrix.of fun l i => Sum.elim (fun i' => b1 i' l) (fun j => b2 j l) i) *
        blk d k (p : F.B) 1) l (Sum.inl i')) = fun l => b1 i' l * p := by
      funext l
      simp [blk, Matrix.mul_diagonal]
    rw [hcol, comb_mul]
    have heq : frob p F.s (e (Sum.inl i')) - algebraMap F.B F.Q (p : F.B) • comb (b1 i') e =
        algebraMap F.B F.Q (p : F.B) • (pinv • frob p F.s (e (Sum.inl i')) - comb (b1 i') e) := by
      rw [smul_sub, smul_smul, hc', one_smul]
    rw [heq]
    have hp := in_span_smul (p : F.B) (hb1 i')
    exact ⟨in_mono le_top hp, fun _ _ => hp⟩
  · have hcol : (fun l => ((Matrix.of fun l i => Sum.elim (fun i' => b1 i' l) (fun j => b2 j l) i) *
        blk d k (p : F.B) 1) l (Sum.inr j)) = fun l => b2 j l := by
      funext l
      simp [blk, Matrix.mul_diagonal]
    rw [hcol]
    exact ⟨hb2 j, fun _ h => absurd h (by simp)⟩
end GlobalTheory.QLog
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
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
set_option maxHeartbeats 1000000
theorem solution : ∀ (p : ℕ) [Fact p.Prime] (C : Type) [Field C] [IsAlgClosed C] [CharZero C] (v : Valuation C NNReal) (O : Type) [CommRing O] [Algebra O C] [Fact ¬IsUnit (p : O)] [IsAdicComplete (Ideal.span {(p : O)}) O] [IsDomain O], v.Integers O → ∀ (ε : PreTilt O p) (hε : IsPrimitiveSystem ε), ∀ F : BFrame ε, ∀ (G : PDivGroup p O) (d : ℕ) (c : QLog.Chart G d) (μ' : Fin d → MvPowerSeries (Fin d ⊕ Fin d) F.B), IsLift F.θ μ' → (∀ i, map F.θ (μ' i) = c.μ i) → ∀ (k : ℕ) (e : Fin d ⊕ Fin k → MvPowerSeries (Fin d) F.Q), IsBasis μ' e → IsAdapted F.θ μ' e → ∃ U : Matrix (Fin d ⊕ Fin k) (Fin d ⊕ Fin k) F.B, ∀ i, In (⊤ : Ideal F.B) (frob p F.s (e i) - comb (fun l => (U * blk d k (p : F.B) 1) l i) e) ∧ ∀ i', i = Sum.inl i' → In (Ideal.span {(p : F.B)}) (frob p F.s (e i) - comb (fun l => (U * blk d k (p : F.B) 1) l i) e) := by
  first | exact @GlobalTheory.QLog.exists_frob_matrix | exact GlobalTheory.QLog.exists_frob_matrix | (intros; apply GlobalTheory.QLog.exists_frob_matrix <;> assumption)
