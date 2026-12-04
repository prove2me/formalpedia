-- Prove2me | solution 1 for GlobalTheory.ProjSpace.exists_smul_eq_primitive
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T22:28:08.804392+00:00
-- url     : https://prove2.me/submissions/c75a4010-8cae-48b4-8dfe-6f4ecd898de1

import Mathlib
import Definitions.hex_e8.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverMorphismRestrictOfRelAmple
import Definitions.hex_35.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsIsGenOfUniqueFactorizationMonoid
import Definitions.hex_e4.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_AwayLiftCompFromZeroRingHom
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_60.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverOfIsPullback
import Definitions.hex_72.hex_af.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsClosedImmersionSigmaDesc
import Definitions.hex_23.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverCompOfIsClosedImmersion
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Semi (LB)
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp spMap PSpace resG IsProjOver)
open GlobalTheory.QCoh.Qcqs GlobalTheory.Cartier GlobalTheory.ProjFrac
attribute [local instance] MvPolynomial.gradedAlgebra
open GlobalTheory GlobalTheory.ProjSpace
variable {R : Type} [CommRing R] {N : ℕ} {A B : Type} [CommRing A] [CommRing B] {Y Z : Scheme.{0}}
variable {V K : Type} [CommRing V] [IsDomain V] [ValuationRing V] [Field K] [Algebra V K] [IsFractionRing V K]
variable (V)
namespace GlobalTheory.ProjSpace
theorem _root_.solution {ι : Type} [Finite ι] {v : ι → K} (hv : v ≠ 0) :
    ∃ (u : Kˣ) (w : ι → V), (∃ i, w i = 1) ∧ algebraMap V K ∘ w = u • v := by
  obtain ⟨k, hk⟩ := Function.ne_iff.1 hv
  have : Nonempty ι := ⟨k⟩
  obtain ⟨i, hi⟩ := Finite.exists_max fun j => ValuationRing.valuation V K (v j)
  have h0 : v i ≠ 0 := fun h => hk (by
    have := hi k
    rwa [h, map_zero, le_zero_iff, map_eq_zero] at this)
  have h1 : ∀ j, ∃ a : V, algebraMap V K a = (v i)⁻¹ * v j := fun j =>
    (ValuationRing.mem_integer_iff V K _).1 (by
      rw [Valuation.mem_integer_iff, map_mul, map_inv₀]
      exact inv_mul_le_one_of_le₀ (hi j) zero_le)
  choose w hw using h1
  refine ⟨(Units.mk0 _ h0)⁻¹, w, ⟨i, IsFractionRing.injective V K ?_⟩, funext fun j => hw j⟩
  rw [hw, inv_mul_cancel₀ h0, map_one]
end GlobalTheory.ProjSpace
