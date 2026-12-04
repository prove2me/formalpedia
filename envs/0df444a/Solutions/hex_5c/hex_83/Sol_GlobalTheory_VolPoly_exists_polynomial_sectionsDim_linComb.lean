-- Prove2me | solution 1 for GlobalTheory.VolPoly.exists_polynomial_sectionsDim_linComb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T07:51:31.845851+00:00
-- url     : https://prove2.me/submissions/e9bed877-b137-4461-b5c7-fb18aec2c365

import Mathlib
import Definitions.hex_b9.hex_40.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_SectionsHaveFiniteDimension
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_2d.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsProjByOfIsPullback
import Definitions.hex_ef.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverIffIsProperAndExistsIsAmpleLB
import Definitions.hex_d4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ClsLinCombSingle
import Definitions.hex_57.hex_90.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsMultigradedHilbertPoly
import Definitions.hex_9a.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsHomogeneousFormEqHighPowerSection
import Definitions.hex_45.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SectionsHaveFiniteDimensionInvarianceIsomorphism
import Definitions.hex_ce.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_PolarizedAbelianAmpleExistsPositiveVolume
import Definitions.hex_cb.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsHomogeneousVolumeVeryAmpleProducts
import Theorems.hex_a5.hex_b4.Thm_GlobalTheory_VolPoly_linComb_eq_gpow
import Theorems.hex_2c.hex_c3.Thm_GlobalTheory_VolPoly_lbIso_lbPow_linComb
import Theorems.hex_a4.hex_c4.Thm_GlobalTheory_VolPoly_exists_polynomial_sectionsDim_multidegree
import Theorems.hex_31.hex_97.Thm_GlobalTheory_AmpleLocal_Gen_mono
import Theorems.hex_5b.hex_81.Thm_GlobalTheory_AmpleLocal_Pack_mono
import Theorems.hex_5b.hex_11.Thm_GlobalTheory_AmpleLocal_Sc_mono
import Theorems.hex_ec.hex_9c.Thm_GlobalTheory_SecDim_lbPow_mul_and_pull_and_sectionsFiniteDim_iso_invariant
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_d8.hex_94.Thm_ReciprocityTheory_CA_ModDepthGE_mono
import Theorems.hex_be.hex_bf.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_mono
import Theorems.hex_f5.hex_db.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_mono
import Theorems.hex_7e.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_linComb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZV
noncomputable section
open GlobalTheory GlobalTheory.VolPoly
open GlobalTheory.AbLaw GlobalTheory.AbLaw.Segre ReciprocityTheory.ChartRestriction.G.Out
variable {K : Type} [Field K] {X : Scheme.{0}}
variable {J : Type} {U : J → X.Opens}
variable {r : ℕ} {σ : Type} (G : Fin r → ∀ i j, Γ(X, U i ⊓ U j)ˣ)
variable {G}
namespace GlobalTheory.VolPoly
theorem _root_.solution {Y : Scheme.{0}} {L : LB Y} (hL : L.IsLB) (p : X ⟶ Sp K) [IsSeparated p]
    {I : Type} [Fintype I] (φ : I → (X ⟶ Y)) (ε : Fin r → I → ℤ) (hr : 1 ≤ r)
    (hva : ∀ k, ∃ (m : ℕ) (th : Fin (m + 1) → (LB.LinComb L φ (ε k)).Sec), VAmp p _ th) :
    ∃ Ψ : MvPolynomial (Fin r) ℚ, ∀ n : Fin r → ℕ, (∀ k, 1 ≤ n k) →
      IsAmpleLB (LB.LinComb L φ (fun i => ∑ k, (n k : ℤ) * ε k i)) ∧ ∀ᶠ e : ℕ in Filter.atTop, ∀ d,
        SectionsHaveFiniteDimension p (lbPow (LB.LinComb L φ (fun i => ∑ k, (n k : ℤ) * ε k i)) e) d →
        (d : ℚ) = MvPolynomial.eval (fun k => ((e * n k : ℕ) : ℚ)) Ψ := by
  choose m th hth using hva
  obtain ⟨Ψ, hΨ⟩ := exists_polynomial_sectionsDim_multidegree (U := LB.wchart L φ) (G := fun k => (LB.LinComb L φ (ε k)).g) p
    (LB.isLB_linComb hL φ 0).cover hr th hth
  refine ⟨Ψ, fun n hn => ?_⟩
  have hM := LB.isLB_linComb hL φ (fun i => ∑ k, (n k : ℤ) * ε k i)
  obtain ⟨h₁, h₂⟩ := hΨ n hn (by rw [← linComb_eq_gpow]; exact hM)
  refine ⟨by rw [linComb_eq_gpow]; exact h₁, h₂.mono fun e he d hd => he d ?_⟩
  rw [← linComb_eq_gpow]
  exact ((GlobalTheory.SecDim.lbPow_mul_and_pull_and_sectionsFiniteDim_iso_invariant K _ p _ (LB.isLB_linComb hM _ _)).2.1 _ (LB.isLB_linComb hL _ _)
    (lbIso_lbPow_linComb hL φ ε n e)).1 _ hd
end GlobalTheory.VolPoly
