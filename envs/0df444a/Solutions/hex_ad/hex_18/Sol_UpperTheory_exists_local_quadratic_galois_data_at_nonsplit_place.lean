-- Prove2me | solution 1 for UpperTheory.exists_local_quadratic_galois_data_at_nonsplit_place
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T14:52:37.475561+00:00
-- url     : https://prove2.me/submissions/19f14eac-9038-4856-91e1-718c74897510

import Definitions.hex_f9.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SimpleTwistedTraceFormulaStable
import Definitions.hex_87.hex_77.Def_Development_AutomorphicArithmetic_Foundations_Convolution_HermitianDescent_IsHerm
import Definitions.hex_91.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaceConjugationPropertiesCmField
import Definitions.hex_5b.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalTwistContinuousInvolutionIntegralProperties
import Definitions.hex_f6.hex_26.Def_Development_AutomorphicArithmetic_UnitaryInvolutions_ExistsLocalQuadraticGaloisDataAtNonsplitPlace
import Theorems.hex_c6.hex_2c.Thm_UpperTheory_G3_FixRing_fixed_ring_data
import Theorems.hex_f5.hex_6f.Thm_GlobalTheory_T_placeConjugation_properties_cmField


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC GlobalTheory.BCT
open scoped Classical TensorProduct
namespace UpperTheory
theorem _root_.solution :
    ∀ (E : Type) [Field E] [NumberField E] [IsCMField E], Unr E → ∀ w : Pl E, ¬ IsSplitAt w →
        ∃ (k : Type) (_ : CommRing k) (_ : IsLocalRing k) (_ : Algebra k (Ov E w)) (c : Ov E w ≃ₐ[k] Ov E w) (ϖ ω : Ov E w),
          UpperTheory.ConvolutionTheory.D.IsGal c 2 ∧ (∀ x : Ov E w, ((c x : Ov E w) : w.adicCompletion E) = cj w x) ∧ c ϖ = ϖ ∧ ϖ ≠ 0 ∧
          (∀ f : ℕ → Ov E w, (∀ m, ∃ e, f (m + 1) - f m = ϖ ^ m * e) → ∃ L, ∀ m, ∃ e, f m - L = ϖ ^ m * e) ∧
          (∀ x : Ov E w, (∀ m : ℕ, ∃ e, x = ϖ ^ m * e) → x = 0) ∧
          Finite (Ov E w ⧸ Ideal.span {ϖ}) ∧ IsUnit (ω - c ω) := by
  intro E _ _ _ hU w hw
  obtain ⟨ϖ, q, hq, -⟩ := ((GlobalTheory.T.placeConjugation_properties_cmField E hU w).2.2.2.1 hw).2.1
  exact UpperTheory.G3.FixRing.fixed_ring_data hq
end UpperTheory
