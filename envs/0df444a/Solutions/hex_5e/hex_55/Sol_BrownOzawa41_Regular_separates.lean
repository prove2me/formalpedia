-- Prove2me | solution 1 for BrownOzawa41.Regular.separates
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:46:36.294802+00:00
-- url     : https://prove2.me/submissions/1f8b47ab-1d96-4ccb-9254-390828a7f997

import Mathlib.Algebra.SkewMonoidAlgebra.Basic
import Mathlib.Algebra.SkewMonoidAlgebra.Lift
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.CompletelyPositiveMap
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.CStarAlgebra.PositiveLinearMap
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Lp.lpHolder
import Definitions.hex_44.hex_bc.Def_BrownOzawa_BrownOzawa419

section
noncomputable section
namespace BrownOzawa41.MatrixTest
open scoped CStarAlgebra
open CStarMatrix

variable {A B : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  {n : Type*} [Fintype n] [DecidableEq n]

end BrownOzawa41.MatrixTest
end

noncomputable section
namespace BrownOzawa41.Regular
open scoped Classical InnerProductSpace CStarAlgebra
open SkewMonoidAlgebra ContinuousLinearMap
variable {G A H : Type*} [Group G] [CStarAlgebra A] [MulSemiringAction G A]
  [SMulCommClass G ℂ A] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable [StarAction G A]

variable (ρ : A →⋆ₐ[ℂ] Op H)

end BrownOzawa41.Regular
end

noncomputable section
namespace BrownOzawa41.Regular
open scoped Classical InnerProductSpace CStarAlgebra
open SkewMonoidAlgebra ContinuousLinearMap
variable {G A H : Type*} [Group G] [CStarAlgebra A] [MulSemiringAction G A]
  [SMulCommClass G ℂ A] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable [StarAction G A]
variable (ρ : A →⋆ₐ[ℂ] Op H)

end BrownOzawa41.Regular
end

noncomputable section
namespace BrownOzawa41.Regular
open scoped Classical InnerProductSpace CStarAlgebra
open SkewMonoidAlgebra ContinuousLinearMap
variable {G A H : Type*} [Group G] [CStarAlgebra A] [MulSemiringAction G A]
  [SMulCommClass G ℂ A] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable [StarAction G A]
variable (ρ : A →⋆ₐ[ℂ] Op H)
variable (hρ : Function.Injective ρ)

theorem blocks (i k : G) (T : Cross ρ G) :
    block ρ i k T = ρ (i⁻¹ • fourier ρ hρ (i*k⁻¹) T) := by
  refine (dense ρ).induction_on T ?_ ?_
  · exact isClosed_eq (continuous_block ρ i k)
      ((iso ρ hρ).continuous.comp ((map_continuous (act (A := A) i⁻¹)).comp
        (fourier ρ hρ (i*k⁻¹)).continuous))
  · intro x
    rw [block_embed, fourier_embed]
end BrownOzawa41.Regular
end

noncomputable section
namespace BrownOzawa41.Regular
open scoped Classical InnerProductSpace CStarAlgebra
open SkewMonoidAlgebra ContinuousLinearMap
variable {G A H : Type*} [Group G] [CStarAlgebra A] [MulSemiringAction G A]
  [SMulCommClass G ℂ A] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable [StarAction G A]
variable (ρ : A →⋆ₐ[ℂ] Op H)
variable (hρ : Function.Injective ρ)

variable [PartialOrder A] [StarOrderedRing A]

end BrownOzawa41.Regular
end

noncomputable section
namespace BrownOzawa41.Regular
open scoped Classical InnerProductSpace CStarAlgebra
open SkewMonoidAlgebra ContinuousLinearMap
variable {G A H : Type*} [Group G] [CStarAlgebra A] [MulSemiringAction G A]
  [SMulCommClass G ℂ A] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable [StarAction G A]
variable (ρ : A →⋆ₐ[ℂ] Op H)
variable (hρ : Function.Injective ρ)

variable [PartialOrder A] [StarOrderedRing A]

set_option maxHeartbeats 1500000

include hρ

end BrownOzawa41.Regular
end
end

open BrownOzawa41
open BrownOzawa41.Regular
open scoped Classical InnerProductSpace CStarAlgebra
open SkewMonoidAlgebra ContinuousLinearMap
variable {G A H : Type*} [Group G] [CStarAlgebra A] [MulSemiringAction G A]
  [SMulCommClass G ℂ A] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable [StarAction G A]
variable (ρ : A →⋆ₐ[ℂ] Op H)
variable (hρ : Function.Injective ρ)
theorem solution (T : Cross ρ G) (hz : ∀ g, fourier ρ hρ g T = 0) : T = 0 := by
  apply Subtype.ext
  change T.val = (0 : Op (K G H))
  apply lp.ext_continuousLinearMap (by norm_num)
  intro k
  apply ContinuousLinearMap.ext
  intro v
  ext i
  have he : block ρ i k T = 0 := by rw [blocks ρ hρ, hz, smul_zero, map_zero]
  exact DFunLike.congr_fun he v
