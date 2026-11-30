-- Prove2me | solution 1 for Formalism.MainNotions.flipOneThree.Pf.rowA_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T15:17:21.113054+00:00
-- url     : https://prove2.me/submissions/89f104e2-5770-4c59-a1bc-017124c506a5

import Definitions.hex_13.hex_f2.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_CoeffSumMonomialLinear
import Definitions.hex_de.hex_8f.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_MemInvariantSectionsIffIntegral
import Definitions.hex_75.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_NuOfLoZero
import Theorems.hex_61.hex_44.Thm_Formalism_MainNotions_flipOneThree_Pf_rowDeg_add
import Theorems.hex_c3.hex_72.Thm_Formalism_GradedWeylDivisibility_rowDeg_add


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.CountingSumsFrames Formalism.GradedWeylDivisibility MvPolynomial Formalism.MainNotions.G.LatticeSystems
namespace Formalism.MainNotions.flipOneThree.Pf
theorem _root_.solution {K : Type} [CommRing K] {k n : ℕ} (a : Fin k) (f g : MvPolynomial (Fin k × Fin n) K) (d d' : ℕ)
    (hf : RowA a f d) (hg : RowA a g d') : RowA a (f * g) (d + d') := by
  classical
  intro u hu
  rw [coeff_mul] at hu
  obtain ⟨x, hx, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hu
  have h1 : coeff x.1 f ≠ 0 := fun h => hne (by rw [h, zero_mul])
  have h2 : coeff x.2 g ≠ 0 := fun h => hne (by rw [h, mul_zero])
  rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hx, rowDeg_add, hf _ h1, hg _ h2]
end Formalism.MainNotions.flipOneThree.Pf
