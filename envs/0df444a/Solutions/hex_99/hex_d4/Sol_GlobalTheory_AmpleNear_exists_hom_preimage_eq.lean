-- Prove2me | solution 1 for GlobalTheory.AmpleNear.exists_hom_preimage_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T09:48:07.862362+00:00
-- url     : https://prove2.me/submissions/b00f2fa4-0a3c-4374-9368-7928435aee4c

import Mathlib
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_IsScalarTowerOfAlgebraMapEq
import Definitions.hex_57.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_ExistsAwayFracOfMemHomLoc
import Definitions.hex_df.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_CubeTotalComplexAcyclicOfSlicesInductionOnCard
import Definitions.hex_9a.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_FirstCohomologyVanishesOfIsoOfIsGen
import Definitions.hex_6c.hex_13.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_SerreVanishingH1Twist
import Definitions.hex_de.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsSectionLiftFibreNoFirstCohomologyStatement
import Definitions.hex_a2.hex_83.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SectionPull
import Definitions.hex_15.hex_69.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsProperOfIsProjBy
import Definitions.hex_29.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsHomogeneousXPowMulAddXPowMul
import Definitions.hex_99.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsHomOfVeryAmpleBy
import Definitions.hex_1f.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_VeryAmpleByPw
import Definitions.hex_32.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_VeryAmpleByPwOfAffineLoci
import Definitions.hex_ba.hex_09.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_RelAmpleIffVeryAmpleBy
import Definitions.hex_ef.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverIffIsProperAndExistsIsAmpleLB
import Definitions.hex_db.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_RelAmpleNearFibreFlatProjective
import Theorems.hex_8f.hex_78.Thm_GlobalTheory_AbLaw_isProper_of_isProjBy
import Theorems.hex_8a.hex_58.Thm_GlobalTheory_ProjQuot_exists_veryAmpleBy_of_ideal
import Theorems.hex_72.hex_d2.Thm_GlobalTheory_SecPullIso_section_pull
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_a2.hex_60.Thm_GlobalTheory_exists_hom_of_veryAmpleBy
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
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
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry DirectSum TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AbLaw TopologicalSpace
open GlobalTheory GlobalTheory.AmpleNear
variable {Y Y₀ : Scheme.{0}} {R K : Type} [CommRing R] [Field K]
namespace GlobalTheory.AmpleNear
theorem _root_.solution (f : Y ⟶ Spec (CommRingCat.of R)) (H : LB Y) (hH : H.IsLB) {n : ℕ}
    (s : Fin (n + 1) → LB.Sec H) (hs : ⨆ i, nonzeroLocus (s i) = ⊤) :
    ∃ (P : Scheme.{0}) (q : P ⟶ Spec (CommRingCat.of R)) (φ : Y ⟶ P) (D : Fin (n + 1) → P.Opens),
      IsProper q ∧ φ ≫ q = f ∧ ⨆ i, D i = ⊤ ∧ (∀ i, IsAffineOpen (D i)) ∧
        ∀ i, φ ⁻¹ᵁ D i = nonzeroLocus (s i) := by
  obtain ⟨P, q, O, t, hO, ht, hJ⟩ := ProjQuot.exists_veryAmpleBy_of_ideal R n ⊥ (fun F hF t => by
    rw [Ideal.mem_bot.1 hF, map_zero]; exact Ideal.zero_mem _)
  obtain ⟨φ, w, h1, h2, h3⟩ := exists_hom_of_veryAmpleBy R P q O n t hO ht Y f H s hH hs
    (fun d F hF h0 k => by
      obtain ⟨m, hm⟩ := (hJ d F hF).1 h0 0
      have : F = 0 := (MvPolynomial.isRegular_X_pow (R := R) (n := (0 : Fin (n + 1))) m).left
        ((Ideal.mem_bot.1 hm).trans (mul_zero _).symm)
      rw [this, map_zero])
  exact ⟨P, q, φ, fun i => nonzeroLocus (t i), isProper_of_isProjBy R P q ⟨O, hO, n, t, ht⟩, h1,
    ht.1, fun i => (ht.2 i).1,
    fun i => ((SecPullIso.section_pull P Y φ O H w hO hH h2 (t i)).2 (s i) (h3 i)).symm⟩
end GlobalTheory.AmpleNear
