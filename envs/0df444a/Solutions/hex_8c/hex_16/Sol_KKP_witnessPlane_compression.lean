-- Prove2me | solution 1 for KKP.witnessPlane_compression
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T12:02:06.781225+00:00
-- url     : https://prove2.me/submissions/b6e95942-6412-4f7c-9733-4d87dee049d4

module
public import Definitions.hex_66.hex_84.Def_KKP_Witness
public import Definitions.hex_32.hex_c1.Def_KKP_Compression
public import Definitions.hex_ce.hex_53.Def_KKP_Certificate
public import Definitions.hex_1e.hex_bd.Def_KKP_SpectralWitness
public import Theorems.hex_10.hex_b3.Thm_KKP_compression_entry
public import Theorems.hex_20.hex_d5.Thm_KKP_normalizeVector_bilinear
public import Theorems.hex_66.hex_34.Thm_KKP_normalizeVector_quadratic
public import Theorems.hex_6c.hex_48.Thm_CounterexampleCertificate_denominator_pos
public import Theorems.hex_62.hex_9d.Thm_KKP_witnessU_norm
public import Theorems.hex_15.hex_86.Thm_KKP_witnessU_quadratic
public import Theorems.hex_9b.hex_95.Thm_KKP_witnessV_norm
public import Theorems.hex_aa.hex_87.Thm_KKP_witnessV_quadratic
public import Theorems.hex_1a.hex_c8.Thm_KKP_witnesses_mixed


set_option autoImplicit true
@[expose] public section
public section
open KKP
open Matrix
namespace KKP
theorem _root_.solution (s : ℕ) (hs : 3 ≤ s) :
    (witnessPlane s)ᵀ * (bridgeGraph s).adjMatrix ℝ * witnessPlane s =
      !![2 * (s : ℝ), compressionOffDiagonal s;
         compressionOffDiagonal s, (114 * (s : ℝ) - 6) / (37 * (s : ℝ) - 1)] := by
  have hs0 : 0 < s := by omega
  have hsr : 0 < (s : ℝ) := by exact_mod_cast hs0
  have hr : (3 : ℝ) ≤ s := by exact_mod_cast hs
  have hu : 0 ≤ witnessU s ⬝ᵥ witnessU s := by rw [witnessU_norm]; positivity
  have hv : 0 ≤ witnessV s ⬝ᵥ witnessV s := by
    rw [witnessV_norm s hs0]
    exact mul_nonneg hsr.le (CounterexampleCertificate.denominator_pos _ hr).le
  have hsym : (bridgeGraph s).adjMatrix ℝ = ((bridgeGraph s).adjMatrix ℝ)ᵀ :=
    (bridgeGraph s).transpose_adjMatrix |>.symm
  ext i j
  rw [compression_entry]
  fin_cases i <;> fin_cases j
  · change normalizeVector (witnessU s) ⬝ᵥ (bridgeGraph s).adjMatrix ℝ *ᵥ
        normalizeVector (witnessU s) = 2 * (s : ℝ)
    rw [normalizeVector_quadratic _ _ hu, witnessU_quadratic s hs0, witnessU_norm]
    field_simp
    all_goals ring
  · change normalizeVector (witnessU s) ⬝ᵥ (bridgeGraph s).adjMatrix ℝ *ᵥ
        normalizeVector (witnessV s) = compressionOffDiagonal s
    rw [normalizeVector_bilinear, witnesses_mixed s hs0, witnessU_norm, witnessV_norm s hs0]
    rfl
  · change normalizeVector (witnessV s) ⬝ᵥ (bridgeGraph s).adjMatrix ℝ *ᵥ
        normalizeVector (witnessU s) = compressionOffDiagonal s
    rw [dotProduct_mulVec, ← mulVec_transpose, ← hsym, dotProduct_comm]
    rw [normalizeVector_bilinear, witnesses_mixed s hs0, witnessU_norm, witnessV_norm s hs0]
    rfl
  · change normalizeVector (witnessV s) ⬝ᵥ (bridgeGraph s).adjMatrix ℝ *ᵥ
        normalizeVector (witnessV s) = (114 * (s : ℝ) - 6) / (37 * (s : ℝ) - 1)
    rw [normalizeVector_quadratic _ _ hv, witnessV_quadratic s hs0, witnessV_norm s hs0]
    field_simp
    all_goals ring
end KKP
