-- Prove2me | solution 1 for P2M_Formalism_MainNotions_StandardLattice_card_GL_eq_pow_mul_prod__2aa42040430f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T08:14:29.684361+00:00
-- url     : https://prove2.me/submissions/4ce13ed0-9859-47ea-b6c5-bb25b1852bb4

import Definitions.hex_d7.hex_4f.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_PartFiveExplicitOfPropositions
import Definitions.hex_c9.hex_b5.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_LemmaFiveOneOfTheoremTwo
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.StandardLattice
open NumberField Formalism.BasicNotions Finset
namespace Formalism.MainNotions.StandardLattice
theorem _root_.solution (F : Type) [Field F] [Fintype F] [DecidableEq F] (n : ℕ) :
    (Fintype.card (GL (Fin n) F) : ℝ) =
      (Fintype.card F : ℝ) ^ (n * n) * ∏ i ∈ range n, (1 - ((Fintype.card F : ℝ)⁻¹) ^ (i + 1)) := by
  rw [← Nat.card_eq_fintype_card, Matrix.card_GL_field, Nat.cast_prod,
    Fin.prod_univ_eq_prod_range (fun i => (((Fintype.card F) ^ n - (Fintype.card F) ^ i : ℕ) : ℝ)) n]
  have hq1 : 1 ≤ Fintype.card F := Fintype.card_pos
  have hq : (0 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast hq1
  have hq0 : (Fintype.card F : ℝ) ≠ 0 := hq.ne'
  have key : ∀ i ∈ range n, (((Fintype.card F) ^ n - (Fintype.card F) ^ i : ℕ) : ℝ) =
      (Fintype.card F : ℝ) ^ n * (1 - ((Fintype.card F : ℝ)⁻¹) ^ (n - 1 - i + 1)) := by
    intro i hi
    have hin : i < n := Finset.mem_range.mp hi
    have hle : (Fintype.card F) ^ i ≤ (Fintype.card F) ^ n := Nat.pow_le_pow_right hq1 hin.le
    have e1 : n - 1 - i + 1 = n - i := by omega
    have e2 : (Fintype.card F : ℝ) ^ n = (Fintype.card F : ℝ) ^ (n - i) * (Fintype.card F : ℝ) ^ i := by
      rw [← pow_add, Nat.sub_add_cancel hin.le]
    rw [Nat.cast_sub hle, e1]
    push_cast
    rw [e2, inv_pow]
    field_simp
  rw [Finset.prod_congr rfl key, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, ← pow_mul]
  congr 1
  exact Finset.prod_range_reflect (fun j => 1 - ((Fintype.card F : ℝ)⁻¹) ^ (j + 1)) n
end Formalism.MainNotions.StandardLattice
