-- Prove2me | solution 1 for GlobalTheory.ArithCurveFinite.isFinite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-07T18:45:26.983862+00:00
-- url     : https://prove2.me/submissions/7a7ee223-07f0-4062-8ccd-f5626356acaf

import Mathlib
import Definitions.hex_5d.hex_be.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingKrullDimIntegers
import Definitions.hex_28.hex_7b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqOfSpecializesOfFinite
import Definitions.hex_c5.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmallSectionHeightLowerBound
import Definitions.hex_f5.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ArithmeticVarietyDimZeroFinite
import Theorems.hex_c3.hex_3e.Thm_GlobalTheory_ArithCurveFinite_finite_of_isClosed
import Theorems.hex_ba.hex_fa.Thm_GlobalTheory_IsArithVar_isNoetherian
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_77.hex_7c.Thm_ReciprocityTheory_L2DbarEstimates_Ck_continuous
import Theorems.hex_d4.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_continuous


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo Formalism.BasicNotions
open GlobalTheory GlobalTheory.ArithCurveFinite
namespace GlobalTheory.ArithCurveFinite
theorem _root_.solution : ∀ (k : Type) [CommRing k] (Z : Scheme.{0}) (q : Z ⟶ Sp k), IsArithVar q 0 → IsFinite q := by
  intro k _ Z q hZ
  have := hZ.isIntegral
  have := hZ.isNoetherian
  have := GlobalTheory.Mean4O.isProper_int hZ
  let t := q ≫ spMap (Int.castRingHom k)
  have hd : topologicalKrullDim Z = 1 := hZ.dim_eq
  have := hZ.charZero
  have : CharZero Z.functionField := ((Z.germToFunctionField ⊤).hom.charZero_iff
    (Z.germToFunctionField_injective ⊤)).1 this
  have : CharZero (Z.residueField (genericPoint Z)) :=
    (RingHom.charZero_iff (R := Z.functionField) (Z.residue (genericPoint Z)).hom.injective).1 this
  have h0 : (t (genericPoint Z)).asIdeal = ⊥ := GlobalTheory.Mean4O.asIdeal_eq_bot t _
  have hb : ¬ (⊥ : Ideal ℤ).IsMaximal := fun h => Int.not_isField (Ring.isField_iff_maximal_bot.2 h)
  have : LocallyQuasiFinite t := by
    refine .of_finite_preimage_singleton t fun (y : PrimeSpectrum ℤ) => ?_
    by_cases hy : y.asIdeal = ⊥
    · refine (Set.finite_singleton (genericPoint Z)).subset fun z hz => ?_
      by_contra hne
      have h1 := t.isClosedMap _ (GlobalTheory.SmallSecHeight.isClosed_of_ne hd hne)
      rw [Set.image_singleton, show t z = y from hz] at h1
      exact hb (hy ▸ (PrimeSpectrum.isClosed_singleton_iff_isMaximal y).1 h1)
    · refine finite_of_isClosed hd (((PrimeSpectrum.isClosed_singleton_iff_isMaximal y).2
        (y.isPrime.isMaximal hy)).preimage t.continuous) fun h => hy ?_
      rw [← show t (genericPoint Z) = y from h]
      exact h0
  have : IsFinite t := .of_isProper_of_locallyQuasiFinite t
  exact IsFinite.of_comp q (spMap (Int.castRingHom k))
end GlobalTheory.ArithCurveFinite
