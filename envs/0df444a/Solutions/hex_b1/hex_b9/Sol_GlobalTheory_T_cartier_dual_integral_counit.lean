-- Prove2me | solution 1 for GlobalTheory.T.cartier_dual_integral_counit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-18T00:58:45.701488+00:00
-- url     : https://prove2.me/submissions/bafbfe95-043b-42dd-a73e-9d339bdb2ee3

import Mathlib
import Definitions.hex_1b.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CartierDualIntegralCounit
import Mathlib
import Definitions.hex_3a.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsMulVal
import Definitions.hex_eb.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CartierDualIntegralCounitStatement
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_d3.hex_0b.Thm_GlobalTheory_HopfFourier_surjective_of_integral_sq_card
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField WithConv
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.PerfdLat GlobalTheory.GroupBplus GlobalTheory.GroupBplus.Aff
open Coalgebra Bialgebra
open GlobalTheory.DeRham (spOver spOver_comp)
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R K : Type) [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [Field K] [IsAlgClosed K] [CharZero K] [Algebra R K] [IsFractionRing R K] (A : Type) [CommRing A] [HopfAlgebra R A] [IsCocomm R A] [Module.Finite R A] [Module.Projective R A] (f : CartierDual R A →ₐc[R] A) (Λ : CartierDual R A) (y : R), (∀ d : CartierDual R A, d * Λ = algebraMap R _ (Coalgebra.counit (R := R) d) * Λ) → Coalgebra.counit (R := R) Λ = y → algebraMap R K y ^ 2 = (Nat.card (A →ₐ[R] K) : K) → Function.Injective f → Function.Surjective f := by
  first | exact @GlobalTheory.HopfFourier.surjective_of_integral_sq_card | exact GlobalTheory.HopfFourier.surjective_of_integral_sq_card | (intros; apply GlobalTheory.HopfFourier.surjective_of_integral_sq_card <;> assumption)
end _root_.GlobalTheory.T
