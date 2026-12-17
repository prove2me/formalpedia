-- Prove2me | solution 1 for GlobalTheory.UMinQF.addFun_finite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T15:12:53.637125+00:00
-- url     : https://prove2.me/submissions/c6744c9c-a742-4d2c-a31a-f08649761c1a

import Mathlib
import Definitions.hex_24.hex_1d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SymTupOne
import Definitions.hex_71.hex_89.Def_Development_AbelianVarietyTheory_Statements_TorsionEndomorphisms_EndDeterminedOnTorsion
import Definitions.hex_80.hex_22.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_MinSt2
import Definitions.hex_d0.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteIntegerRingActionsPrincipallyPolarisedStatement
import Definitions.hex_a4.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModuliGeometricPointEqOfSameFibreActionLevelStatement
import Definitions.hex_4b.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarizationPartBaseChange
import Definitions.hex_58.hex_10.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_VtUniq
import Definitions.hex_f1.hex_70.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_PushEquivSymmLeft
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_b5.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SABBaseChangeSt
import Definitions.hex_b9.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryModuliFinitePointsWithGivenPolarisedFibre
import Theorems.hex_63.hex_86.Thm_Formalism_L2_Col_Deco_Ok_ext_on
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ZM GlobalTheory.ZH GlobalTheory.UMin GlobalTheory.UPoinc GlobalTheory.Ex.OneGen
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.UMinQF
namespace GlobalTheory.UMinQF
theorem _root_.solution {La Q : Type} [AddCommGroup La] [Module.Finite ℤ La] [CommGroup Q] (T : Set Q) (hT : T.Finite) :
    {f : La → Q | (∀ a b, f (a + b) = f a * f b) ∧ ∀ a, f a ∈ T}.Finite := by
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := ℤ) (M := La)
  let hom : ∀ f : La → Q, (∀ a b, f (a + b) = f a * f b) → La →ₗ[ℤ] Additive Q := fun f hf =>
    (AddMonoidHom.mk' (fun a => Additive.ofMul (f a)) (fun a b => by rw [hf]; rfl)).toIntLinearMap
  refine Set.Finite.of_injOn (f := fun f (g : s) => f g) (t := {v : s → Q | ∀ i, v i ∈ T})
    (fun f hf => fun g => hf.2 g) (fun f hf f' hf' h => ?_) (Set.Finite.pi' fun _ => hT)
  have := LinearMap.ext_on hs (f := hom f hf.1) (g := hom f' hf'.1) (fun g hg => by
    show Additive.ofMul (f g) = Additive.ofMul (f' g)
    exact congrArg Additive.ofMul (congrFun h ⟨g, hg⟩))
  funext a
  exact congrArg Additive.toMul (LinearMap.congr_fun this a)
end GlobalTheory.UMinQF
