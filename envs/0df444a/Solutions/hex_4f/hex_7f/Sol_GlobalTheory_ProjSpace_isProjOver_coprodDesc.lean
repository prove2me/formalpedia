-- Prove2me | solution 1 for GlobalTheory.ProjSpace.isProjOver_coprodDesc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T05:20:07.977485+00:00
-- url     : https://prove2.me/submissions/4c765c9b-f933-49af-9204-ddef15f895ff

import Mathlib
import Definitions.hex_e8.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverMorphismRestrictOfRelAmple
import Definitions.hex_35.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsIsGenOfUniqueFactorizationMonoid
import Definitions.hex_e4.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_AwayLiftCompFromZeroRingHom
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_60.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverOfIsPullback
import Definitions.hex_72.hex_af.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsClosedImmersionSigmaDesc
import Definitions.hex_23.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverCompOfIsClosedImmersion
import Theorems.hex_4b.hex_7a.Thm_GlobalTheory_ProjSpace_isProjOver_sigmaDesc
import Theorems.hex_dc.hex_ad.Thm_GlobalTheory_ProjPoint_hom_ext
import Theorems.hex_42.hex_49.Thm_GlobalTheory_ProjSpace_isProjOver_of_isIso_comp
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
variable (I : HomogeneousIdeal (grading R N))
namespace GlobalTheory.ProjSpace
theorem _root_.solution {f : Y ⟶ Sp R} {g : Z ⟶ Sp R} (hf : IsProjOver f) (hg : IsProjOver g) :
    IsProjOver (coprod.desc f g) := by
  refine isProjOver_of_isIso_comp (coprodIsoSigma Y Z).inv ?_
  convert isProjOver_sigmaDesc (T := fun i : ULift.{0} WalkingPair => i.1.casesOn Y Z)
    (fun i => Sigma.ι (fun i : ULift.{0} WalkingPair => (i.1.casesOn Y Z : Scheme.{0})) i ≫
      (coprodIsoSigma Y Z).inv ≫ coprod.desc f g) ?_ using 1
  · exact Sigma.hom_ext _ _ fun i => by rw [Sigma.ι_desc]
  · rintro ⟨_ | _⟩
    · rwa [← Category.assoc, ι_left_coprodIsoSigma_inv, coprod.inl_desc]
    · rwa [← Category.assoc, ι_right_coprodIsoSigma_inv, coprod.inr_desc]
end GlobalTheory.ProjSpace
