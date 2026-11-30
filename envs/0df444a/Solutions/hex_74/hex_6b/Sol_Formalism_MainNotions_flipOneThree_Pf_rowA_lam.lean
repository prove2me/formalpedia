-- Prove2me | solution 1 for Formalism.MainNotions.flipOneThree.Pf.rowA_lam
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T22:20:32.913212+00:00
-- url     : https://prove2.me/submissions/9fe932e9-8ac3-493c-901d-89128de1daaf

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
theorem _root_.solution (hC : LamCoeffP) (hR : SubRowP) (K : Type) [Field K] (r : ℕ)
    (L : MvPolynomial (Bool × (Fin r × Fin r)) K →ₗ[K] K) (a : Fin (r + 1 + 1))
    (v t : MvPolynomial (Fin (r + 1 + 1) × Fin (r + 1 + 1)) K) (d d' : ℕ) (hv : RowA a v d) (ht : RowA a t d') :
    RowA a (lamOf K r L (blockEmb K true v * blockEmb K false t)) (d + d') := by
  classical
  intro u hu
  rw [hC] at hu
  obtain ⟨x, hx, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hu
  have h1 : coeff x.1 (subY K r v) ≠ 0 := fun h => hne (by rw [h, map_zero, zero_mul, map_zero])
  have h2 : coeff x.2 (subY K r t) ≠ 0 := fun h => hne (by rw [h, map_zero, mul_zero, map_zero])
  rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hx, rowDeg_add, hR K r a d v hv _ h1, hR K r a d' t ht _ h2]
end Formalism.MainNotions.flipOneThree.Pf
