-- Prove2me | solution 1 for GlobalTheory.DatumLaw.Pat.lamF_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T20:39:11.628534+00:00
-- url     : https://prove2.me/submissions/0a560300-9329-427a-885a-3dede65888b3

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_62.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsRowFrame
import Definitions.hex_d8.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LambdaCharSymMulInvEqOne
import Definitions.hex_2b.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemZmuOfPowPred
import Definitions.hex_bb.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PhiMapsAndOmegaLaw
import Theorems.hex_56.hex_79.Thm_GlobalTheory_DatumLaw_Pat_superdiag
import Theorems.hex_64.hex_0d.Thm_GlobalTheory_DatumLaw_Pat_block
import Theorems.hex_e3.hex_07.Thm_GlobalTheory_DatumLaw_matrixExtendByZero_mul
import Theorems.hex_b6.hex_74.Thm_GlobalTheory_DatumLaw_blk_le
import Theorems.hex_4b.hex_55.Thm_GlobalTheory_SymLevelInv_block
import Theorems.hex_06.hex_10.Thm_GlobalTheory_SymLevelInv_superdiag


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.TwU
noncomputable section
open GlobalTheory GlobalTheory.DatumLaw
open Loc LocE
variable {κ : Type} [CommRing κ]
variable {k rS r t a : ℕ} {A B C : ℕ → ℕ → κ}
variable {K : Type} [Field K]
namespace GlobalTheory.DatumLaw
namespace Pat
theorem _root_.solution (ψ : AddChar κ K) (χ : ℕ → κˣ →* Kˣ) (hk : k ≤ r) {j : ℕ} (ha : r + j * t ≤ a)
    (hA : Pat k rS r t a A) (hB : Pat k rS r t a B)
    (hC : ∀ p p', p < a → p' < a → C p p' = ∑ l ∈ Finset.range a, A p l * B l p') :
    lamF ψ χ k r t j C = lamF ψ χ k r t j A * lamF ψ χ k r t j B := by
  have hra : r ≤ a := le_trans (Nat.le_add_right _ _) ha
  unfold lamF
  rw [mul_mul_mul_comm, ← AddChar.map_add_eq_mul, ← Finset.prod_mul_distrib, add_add_add_comm,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  congr 1
  · congr 2
    · refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_range] at hi
      exact hA.superdiag hra hB hC (by omega) (by omega)
    · refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_range] at hi
      exact hA.superdiag hra hB hC (by omega) (by omega)
  · refine Finset.prod_congr rfl fun i hi => ?_
    rw [hA.block hB hC (blk_le (Finset.mem_range.1 hi) ha), matrixExtendByZero_mul]
end Pat
end GlobalTheory.DatumLaw
