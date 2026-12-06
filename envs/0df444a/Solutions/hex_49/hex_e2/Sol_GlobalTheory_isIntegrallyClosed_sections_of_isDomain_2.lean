-- Prove2me | solution 2 for GlobalTheory.isIntegrallyClosed_sections_of_isDomain
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T17:48:11.544521+00:00
-- url     : https://prove2.me/submissions/af68b983-632f-4998-9b1b-caa7e2f62514

import Mathlib
import Definitions.hex_a5.hex_7d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SerreHolomorphicSections_4138b238f6add6c7
import Definitions.hex_43.hex_57.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsEqMulOfContinuousOnQuotient
import Definitions.hex_a5.hex_67.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsNeZeroIsStandardSmoothOfRelativeDimension
import Definitions.hex_5c.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEqOfContinuousQuotientAlgHom
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_e7.hex_d0.Thm_P2M_UpperTheory_Reformulated_B_Qe3b_measurePreserving_swapPi__572dad87e320


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Set
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open GlobalTheory GlobalTheory.CxPts
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution {Y : Scheme.{0}}
    (hY : ∀ y : Y, IsIntegrallyClosed (Y.presheaf.stalk y)) {U : Y.Opens} (hU : IsAffineOpen U)
    [IsDomain Γ(Y, U)] : IsIntegrallyClosed Γ(Y, U) := by
  refine IsIntegrallyClosed.of_localization_maximal fun p _ hp ↦ ?_
  let P : Spec Γ(Y, U) := ⟨p, hp.isPrime⟩
  have hy : hU.fromSpec P ∈ U := hU.range_fromSpec.le ⟨P, rfl⟩
  letI : Algebra Γ(Y, U) (Y.presheaf.stalk (hU.fromSpec P)) :=
    Y.presheaf.algebra_section_stalk (U := U) ⟨_, hy⟩
  have h : IsLocalization p.primeCompl (Y.presheaf.stalk (hU.fromSpec P)) :=
    hU.isLocalization_stalk' P hy
  have := hY (hU.fromSpec P)
  exact IsIntegrallyClosed.of_equiv (R := Y.presheaf.stalk (hU.fromSpec P))
    (IsLocalization.algEquiv p.primeCompl (Y.presheaf.stalk (hU.fromSpec P))
      (Localization.AtPrime p)).toRingEquiv
end GlobalTheory
