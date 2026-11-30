-- Prove2me | solution 1 for Formalism.MainNotions.DiscreteSeriesWeylDimension.lWeylU_of_open
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T20:04:20.279478+00:00
-- url     : https://prove2.me/submissions/e306dfbe-5d64-4758-b1fa-8209fe4a056a

import Definitions.hex_51.hex_40.Def_Formalism_SharpRestriction_CuspSpanNormBounds_StandingHypothesesHoldFamily
import Definitions.hex_91.hex_56.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_NumericSettingWithGapSatisfiable
import Definitions.hex_ca.hex_dd.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AutLzFiniteOfLoop
import Definitions.hex_51.hex_b9.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SfromGLx
import Mathlib
import Definitions.hex_23.hex_0b.Def_Formalism_FormalDegreeBessel_FinalDS
import Definitions.hex_c0.hex_e3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_DiscreteSeriesWeylDimension
import Theorems.hex_71.hex_fe.Thm_Formalism_MainNotions_DiscreteSeriesWeylDimension_dimPiU_eq
import Theorems.hex_5b.hex_c3.Thm_Formalism_MainNotions_DiscreteSeriesWeylDimension_uS_anti
import Theorems.hex_f2.hex_a1.Thm_Formalism_NormUnitaryCountingLemmas_Final_cb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open MeasureTheory Finset
open scoped Matrix
noncomputable section
namespace Formalism.MainNotions.DiscreteSeriesWeylDimension
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Family
variable {eps : ℝ} (Fm : FamP eps)
private theorem isHCParam_uS' (D : D7) (w : D.what₂.Word) (τ : D.what₂.Tau) :
    Formalism.QuantumDeterminants.IsHCParam (uS D w τ) := by
  refine ⟨uS_anti D w τ, fun a => ?_⟩
  obtain ⟨z, hz⟩ := (D.hcW w τ).u_half a
  obtain ⟨r, hr⟩ := D.R.k_even
  have hk : (D.R.k : ℝ) = r + r := by exact_mod_cast hr
  refine ⟨z + 1 - r, ?_⟩
  show ((D.hcW w τ).u a : ℝ) - ((D.R.k : ℝ) - 1) / 2 = ((z + 1 - r : ℤ) : ℝ)
  rw [hz, hk]
  push_cast
  ring
end Family
section SmallRank
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
end SmallRank
section FamilyDS
variable {eps : ℝ} (Fm : FamP eps)
end FamilyDS
section FamilyRk
variable {eps : ℝ} (Fm : FamP eps)
end FamilyRk
section FamilyExp
variable {eps : ℝ} (Fm : FamP eps)
end FamilyExp
section FamilyExp2
variable {eps : ℝ} (Fm : FamP eps)
end FamilyExp2
section FamilyRigid
variable {eps : ℝ} (Fm : FamP eps)
end FamilyRigid
section FiniteOrder
open Polynomial
end FiniteOrder
section FiniteOrderMat
open Polynomial
variable {R : Type*} [CommRing R] [IsDomain R] {N : Type*} [Fintype N] [DecidableEq N]
end FiniteOrderMat
end Formalism.MainNotions.DiscreteSeriesWeylDimension
end
end

set_option autoImplicit false
open MeasureTheory Finset
open scoped Matrix
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DiscreteSeriesWeylDimension
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {eps : ℝ} (Fm : FamP eps)
namespace Formalism.MainNotions.DiscreteSeriesWeylDimension
theorem _root_.solution (weylLawBound : LocalBesselAndTopKernel.FirstSizeStatement) (hE : HighestWeightExists) :
    ∀ Cg cb Cu cT CT C0, VanishingOnXAndXPlus.FamilyWeylDimensionVandermondeQuotient Fm Cg cb Cu cT CT C0 := by
  intro Cg cb Cu cT CT C0
  unfold VanishingOnXAndXPlus.FamilyWeylDimensionVandermondeQuotient OwnEv
  refine ⟨0, fun x _ i => ?_⟩
  intro _ w τ
  exact dimPiU_eq weylLawBound (uS_anti _ w τ) (hE _ _ (isHCParam_uS' _ w τ))
end Formalism.MainNotions.DiscreteSeriesWeylDimension
