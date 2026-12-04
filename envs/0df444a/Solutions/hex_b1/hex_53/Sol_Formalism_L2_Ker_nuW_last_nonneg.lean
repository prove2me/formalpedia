-- Prove2me | solution 1 for Formalism.L2.Ker.nuW_last_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T00:17:14.76991+00:00
-- url     : https://prove2.me/submissions/d3287763-c0ee-4a34-8112-eb2e02f9f324

import Mathlib
import Definitions.hex_a8.hex_04.Def_Formalism_LocalToGlobal_KernelLattices_ColInst
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Definitions.hex_04.hex_89.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_StdOK
import Definitions.hex_d5.hex_7f.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_PeriodLatticeFinitelyGenerated
import Definitions.hex_f1.hex_20.Def_Formalism_LocalToGlobal_Columns_CyclotomicIsCyclotomicExtension
import Definitions.hex_30.hex_6d.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ColInst
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_01.hex_4b.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_SC_gen
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_0b.hex_cd.Thm_Formalism_MainNotions_GlobalTheoryTheory_ThLink_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Host Formalism.FrobeniusOrbits
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R)
namespace Formalism.L2.Ker
theorem _root_.solution (u : Pr.Word) (i : ℕ) (hi : i < R.m) (τ : X.Tau) : 0 ≤ (W.nuW u (i + 1) τ).detShift := by
  have hNpos : 0 < R.N i := R.N_pos i
  have h1 : (W.nuW u (i + 1) τ).detShift =
      (Examples₂.lamOf (W.hc u τ) i).w ⟨R.N i - 1, by omega⟩ + ⌊wG R ((W.hc u τ).e ⟨i, hi⟩) (i + 1)⌋ := by
    show (shiftW (W.lamN u i τ) ⌊wG R ((RowPar.of (W.hc u τ)).eAt i) (i + 1)⌋).detShift = _
    unfold DomWeight.detShift RowPar.eAt
    rw [dif_pos hNpos, dif_pos hi]
    rfl
  have a1 : (((Examples₂.lamOf (W.hc u τ) i).w ⟨R.N i - 1, by omega⟩ : ℤ) : ℚ) = Examples₂.wtN (W.hc u τ) (R.N i - 1) := by
    rw [Examples₂.lamOf_eq (W.hc u τ) i hi.le, Examples₂.wtQ_eq_wtN]
  have hb : Examples₂.blkN R (R.N i) = i := by
    unfold Examples₂.blkN Ranks.N
    rw [Nat.add_sub_cancel_left, Nat.mul_div_cancel _ (Nat.succ_pos _)]
  have a2 : Examples₂.wtN (W.hc u τ) (R.N i) = -wG R ((W.hc u τ).e ⟨i, hi⟩) (i + 1) := by
    have gen : ∀ (c : ℕ) (hc : c < R.m), c = i → -wG R ((W.hc u τ).e ⟨c, hc⟩) (c + 1) = -wG R ((W.hc u τ).e ⟨i, hi⟩) (i + 1) := by
      rintro c hc rfl; rfl
    unfold Examples₂.wtN
    rw [dif_neg (by unfold Ranks.N; omega), dif_pos (by rw [hb]; exact hi)]
    exact gen _ _ hb
  have hlt : R.N i < R.N (i + 1) := by unfold Ranks.N; rw [Nat.succ_mul]; omega
  have hle : R.N (i + 1) ≤ R.N R.m := by
    unfold Ranks.N
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hi) _
  have e : R.N i - 1 + 1 = R.N i := by omega
  have a3 : Examples₂.wtN (W.hc u τ) (R.N i) ≤ Examples₂.wtN (W.hc u τ) (R.N i - 1) := by
    have h := Examples₂.wtN_step (W.hc u τ) (R.N i - 1) (by rw [e]; exact lt_of_lt_of_le hlt hle)
    rwa [e] at h
  obtain ⟨z, hz⟩ := Examples₂.wtQ_int (W.hc u τ) (i + 1) hi ⟨R.N i, hlt⟩
  rw [Examples₂.wtQ_eq_wtN, a2] at hz
  have a4 : ⌊wG R ((W.hc u τ).e ⟨i, hi⟩) (i + 1)⌋ = -z := by
    have : wG R ((W.hc u τ).e ⟨i, hi⟩) (i + 1) = ((-z : ℤ) : ℚ) := by push_cast; linarith
    rw [this, Int.floor_intCast]
  rw [h1, a4]
  have : (z : ℚ) ≤ (((Examples₂.lamOf (W.hc u τ) i).w ⟨R.N i - 1, by omega⟩ : ℤ) : ℚ) := by
    rw [a1, ← hz, ← a2]; exact a3
  have h5 : z ≤ (Examples₂.lamOf (W.hc u τ) i).w ⟨R.N i - 1, by omega⟩ := by exact_mod_cast this
  omega
end Formalism.L2.Ker
