-- Prove2me | solution 1 for Formalism.MainNotions.GlobalTheoryTheory.lowB_ge
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T21:12:14.344352+00:00
-- url     : https://prove2.me/submissions/f039d16d-3b9f-438d-9617-85685c539d82

import Definitions.hex_e2.hex_92.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsF
import Definitions.hex_bb.hex_56.Def_Formalism_SharpRestriction_GlobalSchurBounds_QuadraticLogDerivCongr
import Definitions.hex_9c.hex_8b.Def_Formalism_SharpRestriction_GlobalSchurBounds_Chosen
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_de.hex_f6.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsL
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_0b.hex_cd.Thm_Formalism_MainNotions_GlobalTheoryTheory_ThLink_le
import Theorems.hex_1e.hex_12.Thm_Reformulated_AutPerF_Acris_log_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory
open Formalism.BasicNotions Formalism.MainNotions
namespace Formalism.MainNotions.GlobalTheoryTheory
theorem _root_.solution (D : D7) (sc : Scale) (C0 C Δ : ℝ) (w : ℕ → D.what₂.Tau → ℝ)
    (hB : StandardLattice.DataB D sc C0 Δ w) :
    16 * (D.R.m : ℝ) * sc.L - max C 0 * (sc.L + 1) ≤ StandardLattice.lowB D sc C w := by
  obtain ⟨hv, -, -, hmk, -, hg, hΔ, -, -, -, -, -, hw, hwb, hb0, -⟩ := hB
  have hx := sc.one_lt_alt
  have hk : (1 : ℝ) ≤ D.R.k := by
    have := D.R.m_add_three_le_k
    exact_mod_cast (by omega : 1 ≤ D.R.k)
  have hbpos : 0 < sc.b := Real.exp_pos _
  have hb : ∀ ρ j, j < D.R.m → 4 ≤ StandardLattice.bN D ρ j := by
    intro ρ j
    induction j with
    | zero =>
      intro _
      have h1 := (hb0 ρ).1
      rw [le_div_iff₀ (by linarith)] at h1
      have h4 : (4 : ℝ) ≤ (D.R.k : ℝ) * (4 * Δ) := by nlinarith
      have h5 : (4 : ℝ) * 1 ≤ (D.R.k : ℝ) * (4 * Δ) * sc.x :=
        mul_le_mul h4 hx.le zero_le_one (by linarith)
      linarith
    | succ j ih =>
      intro hj
      have h1 := ih (by omega)
      have h2 := (hw ρ j (by omega)).2.1
      have h3 := hwb ρ j hj
      linarith
  have ht1 : 0 ≤ ∑ j ∈ Finset.range D.R.m,
      (1 / (D.R.f : ℝ)) * ∑ ρ, Real.log (w j ρ * D.host.v / Real.pi) := by
    apply Finset.sum_nonneg
    intro j hj
    apply mul_nonneg (by positivity)
    apply Finset.sum_nonneg
    intro ρ _
    apply Real.log_nonneg
    rw [le_div_iff₀ Real.pi_pos]
    have h1 := (hw ρ j (Finset.mem_range.mp hj)).2.1
    have h2 := hb ρ j (Finset.mem_range.mp hj)
    exact mul_le_mul (by linarith) hv Real.pi_pos.le (by linarith)
  have hgi : ∀ i, 8 * sc.L ≤ Real.log (D.host.g i) := by
    intro i
    have h1 := (hg i).1
    have hkb : sc.b ≤ (D.R.k : ℝ) * sc.b := by nlinarith
    have h2 : Real.log (((D.R.k : ℝ) * sc.b) ^ 8) ≤ Real.log (D.host.g i) :=
      Real.log_le_log (pow_pos (mul_pos (by linarith) hbpos) 8) h1
    rw [Real.log_pow] at h2
    have h3 : sc.L ≤ Real.log ((D.R.k : ℝ) * sc.b) := by
      have := Real.log_le_log hbpos hkb
      rwa [show sc.b = Real.exp sc.L from rfl, Real.log_exp] at this
    push_cast at h2
    linarith
  have hLpos : 0 < sc.L := Real.rpow_pos_of_pos (by linarith) _
  have hm0 : 0 ≤ (D.R.m : ℝ) := Nat.cast_nonneg _
  have ht3 : C * (sc.L + (D.R.m : ℝ) ^ 2 * sc.L / D.R.k) ≤ max C 0 * (sc.L + 1) := by
    have h1 : (D.R.m : ℝ) ^ 2 * sc.L / D.R.k ≤ 1 := by
      rw [div_le_one (by linarith)]; exact hmk
    have h0 : 0 ≤ (D.R.m : ℝ) ^ 2 * sc.L / D.R.k := by positivity
    exact (mul_le_mul_of_nonneg_right (le_max_left C 0) (by linarith)).trans
      (mul_le_mul_of_nonneg_left (by linarith) (le_max_right C 0))
  unfold StandardLattice.lowB
  rw [Fin.sum_univ_two]
  have h6 := mul_le_mul_of_nonneg_left (add_le_add (hgi 0) (hgi 1)) hm0
  linarith
end Formalism.MainNotions.GlobalTheoryTheory
