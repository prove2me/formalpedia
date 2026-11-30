-- Prove2me | solution 1 for GlobalTheory.AmpleSpreadAt.exists_denom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T22:41:40.499147+00:00
-- url     : https://prove2.me/submissions/24b63a37-7e75-475c-be55-4b9174384c9d

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_d6.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissiblePadicIntMaximalIdeal
import Definitions.hex_71.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsIsAffineOpenPreimageBasicOpen
import Definitions.hex_1c.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RelativeAmpleSpreadFromLocalization
import Theorems.hex_cf.hex_09.Thm_GlobalTheory_QCoh_Qcqs_isLocalization_app
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open TopologicalSpace
open GlobalTheory GlobalTheory.AmpleSpreadAt
open GlobalTheory.SecSpread GlobalTheory.LBGerm
variable {R : Type} [CommRing R] {q : PrimeSpectrum R}
  {X X' : Scheme.{0}} {p : X ⟶ Sp R} {φ : X' ⟶ X} {π : X' ⟶ Sp (Localization.AtPrime q.asIdeal)}
namespace GlobalTheory.AmpleSpreadAt
theorem _root_.solution (H : IsPullback φ π p (spMap (algebraMap R (Localization.AtPrime q.asIdeal)))) {U : X.Opens}
    (hU : IsAffineOpen U) (t : Γ(X', φ ⁻¹ᵁ U)) :
    ∃ d ∈ q.asIdeal.primeCompl, ∃ a : Γ(X, U), (φ.app U).hom (constFn p U d) * t = (φ.app U).hom a := by
  let _ := (φ.app U).hom.toAlgebra
  have hl := GlobalTheory.QCoh.Qcqs.isLocalization_app (R := .of R) (L := .of (Localization.AtPrime q.asIdeal))
    q.asIdeal.primeCompl H hU
  obtain ⟨⟨a, ⟨_, d, hd, rfl⟩⟩, e⟩ := @IsLocalization.surj _ _ _ _ _ _ hl t
  exact ⟨d, hd, a, (mul_comm _ _).trans e⟩
end GlobalTheory.AmpleSpreadAt
