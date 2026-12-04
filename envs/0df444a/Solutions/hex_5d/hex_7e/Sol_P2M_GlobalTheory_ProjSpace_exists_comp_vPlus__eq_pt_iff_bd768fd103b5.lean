-- Prove2me | solution 1 for P2M_GlobalTheory_ProjSpace_exists_comp_vPlus__eq_pt_iff_bd768fd103b5
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T22:28:21.65472+00:00
-- url     : https://prove2.me/submissions/e251bac8-b5b3-4c83-b675-3d31e7e324d4

import Mathlib
import Definitions.hex_e8.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverMorphismRestrictOfRelAmple
import Definitions.hex_35.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsIsGenOfUniqueFactorizationMonoid
import Definitions.hex_e4.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_AwayLiftCompFromZeroRingHom
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_60.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverOfIsPullback
import Definitions.hex_72.hex_af.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsClosedImmersionSigmaDesc
import Definitions.hex_23.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverCompOfIsClosedImmersion
import Theorems.hex_01.hex_00.Thm_P2M_GlobalTheory_ProjSpace_exists_comp_vPlus__iff_b777c0dc951b
import Theorems.hex_ff.hex_0e.Thm_GlobalTheory_ProjSpace_appLE_pt_formOn_mul
import Theorems.hex_93.hex_91.Thm_GlobalTheory_Cartier_IsRegularFn_pow
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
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
variable (I : HomogeneousIdeal (grading R N))
namespace GlobalTheory.ProjSpace
theorem _root_.solution (c : R →+* A) (v : Fin (N + 1) → A) (hv : Ideal.span (Set.range v) = ⊤) :
    (∃ ψ : Sp A ⟶ VPlus I, ψ ≫ vPlusι I = pt c v hv) ↔ ∀ f ∈ I, eval₂ c v f = 0 := by
  constructor
  · intro H f hf
    rw [exists_comp_vPlusι_iff] at H
    have key : ∀ n (g : MvPolynomial (Fin (N + 1)) R), g.IsHomogeneous n → g ∈ I → eval₂ c v g = 0 :=
      fun n g hg hI => eq_zero_of_fnOn_eq_zero hv fun i => by
        rw [← appLE_pt_formOn_mul c v hv i (pt_preimage_chart c v hv i).ge hg]
        exact mul_eq_zero_of_left ((congrArg (resG _ (pt_preimage_chart c v hv i).ge) (H i n g hg hI)).trans
          (map_zero _)) _
    rw [← sum_homogeneousComponent f, ← coe_eval₂Hom, map_sum]
    exact Finset.sum_eq_zero fun n _ => key n _ (homogeneousComponent_isHomogeneous n f)
      (decomposition.decompose'_apply f n ▸ I.isHomogeneous n hf)
  · intro H
    refine (exists_comp_vPlusι_iff I _).2 fun i n f hf hI => ?_
    have e := appLE_pt_formOn_mul c v hv i le_rfl hf
    have hu : IsUnit (fnOn (pt c v hv ⁻¹ᵁ chart R N i) (v i)) :=
      isUnit_of_basicOpen_eq _ (by rw [basicOpen_fnOn, pt_preimage_chart, inf_idem])
    rw [H f hI, map_zero, (hu.pow n).mul_left_eq_zero] at e
    rwa [Scheme.Hom.app_eq_appLE]
end GlobalTheory.ProjSpace
