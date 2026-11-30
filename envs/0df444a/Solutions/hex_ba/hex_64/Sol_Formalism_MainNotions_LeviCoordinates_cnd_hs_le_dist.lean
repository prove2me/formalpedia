-- Prove2me | solution 1 for Formalism.MainNotions.LeviCoordinates.cnd_hs_le_dist
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T21:16:01.738047+00:00
-- url     : https://prove2.me/submissions/d1b0a7bf-0b92-48ac-829a-82ac4f65d667

import Definitions.hex_4f.hex_fb.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CndTauSLeHalf
import Definitions.hex_af.hex_b2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_TraceConjMulEqHilbertSchmidt
import Definitions.hex_06.hex_9b.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_IndefiniteUnitaryPreservesForm
import Definitions.hex_0e.hex_65.Def_Formalism_LatticeRigidity_HeightMinimum_PackingCountGeometricMean
import Definitions.hex_ee.hex_d7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CndHsLeDist
import Theorems.hex_16.hex_fb.Thm_Formalism_MainNotions_BridgeLemma_hermitian_of_mem_p
import Theorems.hex_1c.hex_b9.Thm_Formalism_MainNotions_BridgeLemma_hilbert_schmidt_polar_bound
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_d9.hex_fe.Thm_Formalism_REAL_polar_decomposition_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LeviCoordinates
open MeasureTheory NumberField Matrix Finset
open scoped InnerProductSpace ComplexOrder ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData Formalism.MainNotions.BridgeLemma
namespace Formalism.MainNotions.LeviCoordinates
theorem _root_.solution {n : ℕ} (ε : Fin n → Bool) (g : Formalism.REAL.UJ ε) :
    Real.sqrt (Formalism.REAL.hs (umat g)) ≤ Real.sqrt (n : ℝ) * Real.exp (cartanDistance ε g) := by
  have hgU : Formalism.REAL.inUJ ε (umat g) := g.2
  obtain ⟨k₀, X₀, hk, hX, hg⟩ := (Formalism.REAL.polar_decomposition_holds n ε).1 _ hgU
  have hset : {t | ∃ k X : Matrix (Fin n) (Fin n) ℂ, k ∈ Formalism.REAL.Kset ε ∧ Formalism.REAL.inP ε X ∧
      umat g = k * NormedSpace.exp X ∧ t = Real.sqrt (Formalism.REAL.hs X)} = {Real.sqrt (Formalism.REAL.hs X₀)} := by
    ext t
    constructor
    · rintro ⟨k, X, hk', hX', hg', rfl⟩
      have := ((Formalism.REAL.polar_decomposition_holds n ε).2.1 k k₀ X X₀ hk' hk hX' hX (hg'.symm.trans hg)).2
      rw [this]
      rfl
    · intro ht
      exact ⟨k₀, X₀, hk, hX, hg, ht⟩
  have hd : cartanDistance ε g = Real.sqrt (Formalism.REAL.hs X₀) := by
    unfold cartanDistance
    rw [hset, csInf_singleton]
  have h1 := hilbert_schmidt_polar_bound k₀ X₀ hk.1 (hermitian_of_mem_p ε X₀ hX).1
  rw [hd, hg]
  calc Real.sqrt (Formalism.REAL.hs (k₀ * NormedSpace.exp X₀))
      ≤ Real.sqrt ((n : ℝ) * Real.exp (Real.sqrt (Formalism.REAL.hs X₀)) ^ 2) := Real.sqrt_le_sqrt h1
    _ = Real.sqrt (n : ℝ) * Real.exp (Real.sqrt (Formalism.REAL.hs X₀)) := by
        rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (Real.exp_pos _).le]
end Formalism.MainNotions.LeviCoordinates
