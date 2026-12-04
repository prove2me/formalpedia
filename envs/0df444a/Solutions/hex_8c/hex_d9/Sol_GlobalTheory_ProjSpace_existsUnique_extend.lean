-- Prove2me | solution 1 for GlobalTheory.ProjSpace.existsUnique_extend
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T22:57:14.953403+00:00
-- url     : https://prove2.me/submissions/37d733f0-9bd5-4ebf-8735-082e61dc0df2

import Mathlib
import Definitions.hex_e8.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverMorphismRestrictOfRelAmple
import Definitions.hex_35.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsIsGenOfUniqueFactorizationMonoid
import Definitions.hex_e4.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_AwayLiftCompFromZeroRingHom
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_60.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverOfIsPullback
import Definitions.hex_72.hex_af.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsClosedImmersionSigmaDesc
import Definitions.hex_23.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverCompOfIsClosedImmersion
import Theorems.hex_e2.hex_6f.Thm_GlobalTheory_ProjSpace_pt_eq_pt_of_injective
import Theorems.hex_8d.hex_63.Thm_GlobalTheory_ProjSpace_exists_primitive_eq
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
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
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Semi (LB)
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp spMap PSpace resG IsProjOver)
open GlobalTheory.QCoh.Qcqs GlobalTheory.Cartier GlobalTheory.ProjFrac
attribute [local instance] MvPolynomial.gradedAlgebra
open GlobalTheory GlobalTheory.ProjSpace
variable {R : Type} [CommRing R] {N : ℕ} {A B : Type} [CommRing A] [CommRing B] {Y Z : Scheme.{0}}
variable {V K : Type} [CommRing V] [IsDomain V] [ValuationRing V] [Field K] [Algebra V K] [IsFractionRing V K]
namespace GlobalTheory.ProjSpace
theorem _root_.solution (c : R →+* V) (φ : Sp K ⟶ PSpace R N)
    (hφ : φ ≫ PSpace.str R N = spMap ((algebraMap V K).comp c)) :
    ∃! ψ : Sp V ⟶ PSpace R N, ψ ≫ PSpace.str R N = spMap c ∧ spMap (algebraMap V K) ≫ ψ = φ := by
  obtain ⟨w, hw, -, e⟩ := exists_primitive_eq c φ hφ
  refine ⟨pt c w hw, ⟨pt_str c w hw, e⟩, fun ψ hψ => ?_⟩
  obtain ⟨w', hw', rfl⟩ := exists_eq_pt c ψ hψ.1
  exact pt_eq_pt_of_injective c (IsFractionRing.injective V K) hw' hw (hψ.2.trans e.symm)
end GlobalTheory.ProjSpace
