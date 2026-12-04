-- Prove2me | solution 1 for GlobalTheory.SymLevelInv.lamGBS_mul_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T05:29:25.224893+00:00
-- url     : https://prove2.me/submissions/9237b9b9-c741-43b2-bb9e-46ae807b9c1e

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_d8.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LambdaCharSymMulInvEqOne
import Theorems.hex_2d.hex_17.Thm_GlobalTheory_SymLevelInv_unitV_mul_eq_one
import Theorems.hex_06.hex_10.Thm_GlobalTheory_SymLevelInv_superdiag
import Theorems.hex_4b.hex_55.Thm_GlobalTheory_SymLevelInv_block
import Theorems.hex_a3.hex_e8.Thm_GlobalTheory_SymLevelInv_mat_col
import Theorems.hex_40.hex_c0.Thm_GlobalTheory_SymLevelInv_mat_blk
import Theorems.hex_c5.hex_16.Thm_GlobalTheory_SymLevelInv_red_mul_inv
import Theorems.hex_1e.hex_e5.Thm_GlobalTheory_SymLevelInv_redP_superdiag
import Theorems.hex_61.hex_93.Thm_GlobalTheory_SymLevelInv_redP_det_blk

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
noncomputable section
open GlobalTheory GlobalTheory.SymLevelInv
open Loc LocE
namespace GlobalTheory.SymLevelInv
theorem _root_.solution : ∀ (E K : Type) [Field E] [NumberField E] [StarRing E] [Field K] (P : HeightOneSpectrum (𝓞 E)) (q : ℕ), q ≠ 0 → (q : 𝓞 E) ∈ P.asIdeal → ∀ (ψ₀ : AddChar (𝓞 E ⧸ P.asIdeal) K) (χ : ℕ → (𝓞 E ⧸ P.asIdeal)ˣ →* Kˣ) (k₀ rS r t j n : ℕ), k₀ + rS < r → r + j * t ≤ n → ∀ g ∈ LocE.JGsym P q k₀ rS r t n 0, LocE.lamGBS q ψ₀ χ k₀ r t j n 0 g.toLinearMap * LocE.lamGBS q ψ₀ χ k₀ r t j n 0 (g⁻¹).toLinearMap = 1 := by
  intro E K _ _ _ _ P q hq hP ψ₀ χ k₀ rS r t j n hr hn g hg
  have hg' := inv_mem hg
  have hrn : r ≤ n := le_trans (Nat.le_add_right _ _) hn
  have hsd : ∀ p, p + 1 < r → p + 1 ≠ k₀ → redP P (mat g p (p + 1)) +
      redP P (mat (g⁻¹ : Sp E (n + 0) ≃ₗ[E] Sp E (n + 0)) p (p + 1)) = 0 := fun p hp hp' =>
    superdiag hr hrn (fun a b => redP P (mat g a b))
      (fun a b => redP P (mat (g⁻¹ : Sp E (n + 0) ≃ₗ[E] Sp E (n + 0)) a b))
      (mat_col hq hP hr hrn hg) (mat_col hq hP hr hrn hg') p hp hp'
      ((red_mul_inv hg p (p + 1) (by omega)).trans (if_neg (by omega)))
  unfold lamGBS lamGvS
  rw [mul_mul_mul_comm, ← AddChar.map_add_eq_mul, ← Finset.prod_mul_distrib,
    redP_superdiag hr hrn hg, redP_superdiag hr hrn hg', add_add_add_comm,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.sum_eq_zero, Finset.sum_eq_zero,
    add_zero, AddChar.map_zero_eq_one, one_mul]
  · refine Finset.prod_eq_one fun i hi => unitV_mul_eq_one P _ ?_
    rw [Finset.mem_range] at hi
    have hi' : r + i * t + t ≤ n := by
      have : (i + 1) * t ≤ j * t := Nat.mul_le_mul_right t hi
      rw [add_mul, one_mul] at this
      omega
    rw [redP_det_blk hi' hg, redP_det_blk hi' hg']
    refine block hi' (fun a b => redP P (mat g a b))
      (fun a b => redP P (mat (g⁻¹ : Sp E (n + 0) ≃ₗ[E] Sp E (n + 0)) a b))
      (mat_blk hq hP hr hg i) ?_ fun p p' hp _ => red_mul_inv hg p p' hp
    have h := mat_blk hq hP hr hg' (i + 1)
    rwa [add_mul, one_mul, ← add_assoc] at h
  · intro i hi
    rw [Finset.mem_range] at hi
    exact hsd _ (by omega) (by omega)
  · intro i hi
    rw [Finset.mem_range] at hi
    exact hsd _ (by omega) (by omega)
end GlobalTheory.SymLevelInv
