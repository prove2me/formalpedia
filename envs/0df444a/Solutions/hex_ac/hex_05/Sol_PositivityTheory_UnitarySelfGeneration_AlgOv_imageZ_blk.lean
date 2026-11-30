-- Prove2me | solution 1 for PositivityTheory.UnitarySelfGeneration.AlgOv.imageZ_blk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T02:29:03.339664+00:00
-- url     : https://prove2.me/submissions/cccedc23-7f5c-4557-a8ab-f9585c73d437

import Definitions.hex_45.hex_ad.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ConjugateHermitianLineIsometries
import Definitions.hex_07.hex_28.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_HodgeIPIffHodgeFormConj
import Definitions.hex_b3.hex_04.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_OAlgoverAlg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cmp
open ReciprocityTheory.ChartRestriction.G.AI.I4 (imageZ)
open scoped TensorProduct
open PositivityTheory PositivityTheory.UnitarySelfGeneration PositivityTheory.UnitarySelfGeneration.AlgOv
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
variable {I : Type} [Fintype I] (k₀ : K) (ix : I ≃ ι k₀)
namespace PositivityTheory.UnitarySelfGeneration.AlgOv
theorem _root_.solution (y : (Σ k, ι k) → Ω) :
    imageZ (ι := fun _ : Unit => I) (blk k₀ ix) (mCoordIdeal y) =
      mCoordIdeal (ι := fun _ : Unit => I) (y ∘ blk k₀ ix) := by
  have h : ∀ f : MRing (fun _ : Unit => I), mConeMap y (rename (blk k₀ ix) f) =
      rename (fun _ : Unit => k₀) (mConeMap (ι := fun _ : Unit => I) (y ∘ blk k₀ ix) f) := fun f => by
    unfold mConeMap
    induction f using MvPolynomial.induction_on with
    | C n => simp
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p i hp => simp only [map_mul, hp, aeval_X, rename_X, rename_C]; rfl
  ext f
  show mConeMap y (rename (blk k₀ ix) f) = 0 ↔ mConeMap _ f = 0
  rw [h]
  exact map_eq_zero_iff _ (rename_injective _ fun _ _ _ => rfl)
end PositivityTheory.UnitarySelfGeneration.AlgOv
