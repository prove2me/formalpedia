-- Prove2me | solution 1 for GlobalTheory.Mean4O.GeomPt.numberField
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T08:57:45.418655+00:00
-- url     : https://prove2.me/submissions/0fe44f60-7d53-4ed4-a1f8-ba89dfb78733

import Mathlib
import Definitions.hex_e8.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NefFibOfIsNef
import Definitions.hex_aa.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SlopeTestRemainingChoices
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_28.hex_7b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqOfSpecializesOfFinite
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_2a.hex_96.Thm_GlobalTheory_Twist_SecModule_of_injective
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions.WeightThresholdDefs GlobalTheory.ArInt GlobalTheory.Mean4
noncomputable section
open GlobalTheory GlobalTheory.Mean4O
attribute [instance] ArMod.ring ArMod.int
variable {k : Type} [CommRing k] {X X' : Scheme.{0}} {p : X ⟶ Sp k} {q : X' ⟶ Sp k} {ι : k →+* AlgebraicClosure ℚ}
namespace GlobalTheory.Mean4O
namespace GeomPt
theorem _root_.solution {N : ℕ} (hX : IsArithVar p N) (z : GeomPt p ι) : NumberField (X.residueField z.base) := by
  have := z.charZero
  have := isProper_int hX
  let t := p ≫ spMap (Int.castRingHom k)
  have h₁ : (t.residueFieldMap z.base).hom.EssFiniteType :=
    RingHom.EssFiniteType.residueFieldMap (LocallyOfFiniteType.stalkMap t z.base)
  let P : PrimeSpectrum ℤ := t z.base
  let e := (Scheme.Spec.residueFieldIso (.of ℤ) (t z.base)).commRingCatIsoToRingEquiv.symm
  have h₂ : ((t.residueFieldMap z.base).hom.comp e.toRingHom).EssFiniteType :=
    RingHom.EssFiniteType.comp (RingHom.FiniteType.essFiniteType (RingHom.FiniteType.of_surjective _ e.surjective)) h₁
  have h₃ : (algebraMap ℤ P.asIdeal.ResidueField).EssFiniteType :=
    RingHom.essFiniteType_algebraMap.2 inferInstance
  have h₄ := h₃.comp h₂
  rw [RingHom.ext_int (RingHom.comp _ _) (algebraMap ℤ (X.residueField z.base)), RingHom.essFiniteType_algebraMap] at h₄
  have : Algebra.EssFiniteType ℚ (X.residueField z.base) := .of_comp ℤ ℚ _
  have : Algebra.IsAlgebraic ℚ (AlgebraicClosure ℚ) :=
    Subsingleton.elim (AlgebraicClosure.instAlgebra ℚ) (DivisionRing.toRatAlgebra (R := AlgebraicClosure ℚ)) ▸
      AlgebraicClosure.isAlgebraic ℚ
  have : Algebra.IsAlgebraic ℚ (X.residueField z.base) :=
    Algebra.IsAlgebraic.of_injective z.emb.toRatAlgHom z.emb.injective
  exact { to_finiteDimensional := Algebra.finite_of_essFiniteType_of_isAlgebraic }
end GeomPt
end GlobalTheory.Mean4O
