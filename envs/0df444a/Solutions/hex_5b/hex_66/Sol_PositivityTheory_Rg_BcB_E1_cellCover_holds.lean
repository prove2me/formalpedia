-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.E1.cellCover_holds
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:50:06.527178+00:00
-- url     : https://prove2.me/submissions/3e598186-fa07-4b3f-92ed-255f09f5d3a0

import Definitions.hex_ca.hex_f1.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaCellCovers_ContinuousPA
import Definitions.hex_77.hex_4b.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaCellCovers_Mahler
import Theorems.hex_be.hex_6e.Thm_GlobalTheory_AdelicUnitaryTop_t2Space_adeleRing_numberField
import Theorems.hex_99.hex_c4.Thm_GroundTheory_Automorphic_Reduction_posIdele_mul
import Theorems.hex_c6.hex_7b.Thm_PositivityTheory_Rg_BcB_E1_admissible_le_holds
import Theorems.hex_ed.hex_50.Thm_PositivityTheory_Rg_BcB_E1_cellCover_of
import Theorems.hex_10.hex_21.Thm_PositivityTheory_Rg_BcB_E1_continuous_pA
import Theorems.hex_62.hex_8f.Thm_PositivityTheory_Rg_BcB_E1_cover_holds
import Theorems.hex_7b.hex_2b.Thm_PositivityTheory_Rg_BcB_E1_posIdele_val
import Theorems.hex_05.hex_24.Thm_PositivityTheory_Rg_BcB_E1_tor_inv
import Theorems.hex_f6.hex_5b.Thm_PositivityTheory_Rg_BcB_E1_tor_val
import Theorems.hex_6f.hex_76.Thm_PositivityTheory_Rg_Rs_JSqIntGlue_posIdele_congr
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Rs GlobalTheory.CuspRep.CuspidalL2GL PositivityTheory.Rg.BcB.D1
open GroundTheory.Automorphic.Reduction
open scoped ENNReal Pointwise
namespace PositivityTheory.Rg.BcB.E1
theorem conjCpt_of (h : AdmLe) : ConjCpt := by
  intro E _ _ _ n ω t₀ hω ht
  have := GlobalTheory.AdelicUnitaryTop.t2Space_adeleRing_numberField E
  let f : Matrix (Fin n) (Fin n) (Ad E) × (Fin n → Fin n → ℝ) → Matrix (Fin n) (Fin n) (Ad E) :=
    fun p => Matrix.of fun i j => p.1 i j * pA E (p.2 i j)
  have hf : Continuous f := continuous_matrix fun i j =>
    (continuous_fst.matrix_elem i j).mul (continuous_pA.comp ((continuous_apply j).comp ((continuous_apply i).comp continuous_snd)))
  set B := Metric.closedBall (0 : Fin n → Fin n → ℝ) (Real.exp (n * t₀))
  have hB : IsCompact B := isCompact_closedBall _ _
  have k1 := ((hω.1.image Units.continuous_val).prod hB).image hf
  have k2 := (((hω.1.inv.image Units.continuous_val).prod hB).image hf).image MulOpposite.continuous_op
  have key : ∀ x, admitted t₀ x → ∀ c ∈ adelicBorel (K := E) (n := n), ∃ s ∈ B,
      f ((c : GA E n).val, s) = ((An.tor E x : GA E n)⁻¹ * c * An.tor E x).val := by
    intro x hx c hc
    refine ⟨fun i j => if i ≤ j then Real.exp (x j - x i) else 0, ?_, ?_⟩
    · rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (Real.exp_pos _).le]
      intro i
      rw [pi_norm_le_iff_of_nonneg (Real.exp_pos _).le]
      intro j
      split_ifs with hij
      · rw [Real.norm_eq_abs, Real.abs_exp]
        exact Real.exp_le_exp.2 (by linarith [h n t₀ x ht hx i j hij])
      · simp [(Real.exp_pos _).le]
    · ext i j
      rw [tor_inv, Units.val_mul, Units.val_mul, tor_val, tor_val, mul_diagonal, diagonal_mul]
      simp only [f, of_apply]
      split_ifs with hij
      · rw [← posIdele_val, mul_right_comm, ← Units.val_mul, posIdele_mul, mul_comm]
        congr 2
        exact JSqIntGlue.posIdele_congr (by rw [← Real.exp_add, Pi.neg_apply]; ring_nf) _ _
      · have : (c : GA E n).val i j = 0 := hc (not_le.1 hij)
        simp [this]
  refine ⟨_, Units.isClosedEmbedding_embedProduct.isCompact_preimage (k1.prod k2), fun b hb x hx => ⟨?_, ?_⟩⟩
  · obtain ⟨s, hs, e⟩ := key x hx b (hω.2 hb)
    exact ⟨(_, s), ⟨⟨b, hb, rfl⟩, hs⟩, e⟩
  · obtain ⟨s, hs, e⟩ := key x hx b⁻¹ (inv_mem (hω.2 hb))
    refine ⟨_, ⟨(_, s), ⟨⟨b⁻¹, Set.inv_mem_inv.2 hb, rfl⟩, hs⟩, e⟩, ?_⟩
    simp [mul_assoc]
end PositivityTheory.Rg.BcB.E1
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
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.E1
theorem solution : CellCover := by
  exact cellCover_of cover_holds (conjCpt_of admissible_le_holds)
