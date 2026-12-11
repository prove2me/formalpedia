-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GroupLaw.biSt_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-10T21:00:04.935675+00:00
-- url     : https://prove2.me/submissions/c19e4e81-e891-4394-9663-00746d335eb6

import Mathlib
import Definitions.hex_7e.hex_2c.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_HodgeWedgeFields_H1CommutesBaseChange
import Definitions.hex_1f.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechTripleRestrictCompositeInjectiveSecond
import Definitions.hex_42.hex_c5.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrystallinePull2SumCup_58eb8b9f79a66057
import Definitions.hex_79.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BilinearStatementWithDescentHypotheses
import Theorems.hex_09.hex_f4.Thm_GlobalTheory_CompanionTheory_GroupLaw_PO_comp
import Theorems.hex_3c.hex_b5.Thm_GlobalTheory_CompanionTheory_GroupLaw_PF_comp
import Theorems.hex_48.hex_1e.Thm_GlobalTheory_CompanionTheory_GroupLaw_PO_id
import Theorems.hex_23.hex_8a.Thm_GlobalTheory_CompanionTheory_GroupLaw_PF_id
import Theorems.hex_44.hex_0d.Thm_GlobalTheory_CompanionTheory_GroupLaw_PO_one
import Theorems.hex_a8.hex_0e.Thm_GlobalTheory_CompanionTheory_GroupLaw_PF_one
import Theorems.hex_a4.hex_fd.Thm_GlobalTheory_CompanionTheory_GroupLaw_sum_bijective
import Theorems.hex_49.hex_6a.Thm_GlobalTheory_CompanionTheory_GroupLaw_sum_primitive
import Theorems.hex_a8.hex_c2.Thm_P2M_GlobalTheory_CompanionTheory_GroupLaw_ax__mul_8ece5bdb3edd
import Theorems.hex_c4.hex_44.Thm_P2M_GlobalTheory_CompanionTheory_GroupLaw_ax__mul_216a69154382
import Theorems.hex_50.hex_87.Thm_GlobalTheory_CompanionTheory_GroupLaw_hyp_primitive
import Theorems.hex_9f.hex_df.Thm_GlobalTheory_CompanionTheory_GroupLaw_bi_of_pull
import Theorems.hex_28.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_f1
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_4a.hex_78.Thm_GlobalTheory_AbDual_smooth_prod
import Theorems.hex_a5.hex_43.Thm_GlobalTheory_CechDR_isPullForm_pullForm
import Theorems.hex_ce.hex_a4.Thm_GlobalTheory_CechDR_isPullO_pullHO1
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_05.hex_b0.Thm_GlobalTheory_FrameBiextId_hF
import Theorems.hex_38.hex_83.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_AbelianSchemeGerms_isAbelianScheme_tensor
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TensorProduct Opposite MonoidalCategory CartesianMonoidalCategory MonObj KaehlerDifferential
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR MainStatements.Hodge
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GroupLaw
namespace GlobalTheory.CompanionTheory.GroupLaw
theorem _root_.solution : SteinSt → ParSt → AxOSt → AxFormSt → BiSt := by
  intro hS hP hO hF R _ A _ g hA hg
  have hAA := AbelianSchemeGerms.isAbelianScheme_tensor A A hA hA
  have hgg := GlobalTheory.AbDual.smooth_prod hg hg
  have sA : Stein (OAff A.hom) := hS R A g hA hg
  have sAA : Stein (OAff (A ⊗ A).hom) := hS R (A ⊗ A) (g + g) hAA hgg
  have pAA : Par (OAff (A ⊗ A).hom) := (hP R (A ⊗ A) (g + g) hAA hgg).1
  have aO := hO R A g hA hg
  have aF := hF R A g hA hg
  have zO : ∀ c : HO1 (A ⊗ A).hom, PO (ax₁ A) c = 0 → PO (ax₂ A) c = 0 → c = 0 := fun c e₁ e₂ ↦ by
    have k₁ := isPullO_pullHO1 (wOver (ax₁ A)) c
    have k₂ := isPullO_pullHO1 (wOver (ax₂ A)) c
    rw [show pullHO1 (wOver (ax₁ A)) c = 0 from e₁] at k₁
    rw [show pullHO1 (wOver (ax₂ A)) c = 0 from e₂] at k₂
    exact aO c k₁ k₂
  have zF : ∀ c : GlobForm (A ⊗ A).hom, PF (ax₁ A) c = 0 → PF (ax₂ A) c = 0 → c = 0 := fun c e₁ e₂ ↦ by
    have k₁ := isPullForm_pullForm (wOver (ax₁ A)) c
    have k₂ := isPullForm_pullForm (wOver (ax₂ A)) c
    rw [show pullForm (wOver (ax₁ A)) c = 0 from e₁] at k₁
    rw [show pullForm (wOver (ax₂ A)) c = 0 from e₂] at k₂
    exact aF c k₁ k₂
  have o1 : ∀ x, PO (ax₁ A) (PO (fst A A) x) = x := fun x ↦ by rw [← PO_comp, lift_fst, PO_id]
  have o2 : ∀ x, PO (ax₁ A) (PO (snd A A) x) = 0 := fun x ↦ by rw [← PO_comp, lift_snd, PO_one]
  have o3 : ∀ x, PO (ax₂ A) (PO (fst A A) x) = 0 := fun x ↦ by rw [← PO_comp, lift_fst, PO_one]
  have o4 : ∀ x, PO (ax₂ A) (PO (snd A A) x) = x := fun x ↦ by rw [← PO_comp, lift_snd, PO_id]
  have o5 : ∀ x, PO (ax₁ A) (PO (μ : A ⊗ A ⟶ A) x) = x := fun x ↦ by
    rw [← PO_comp, ax₁_mul, PO_id]
  have o6 : ∀ x, PO (ax₂ A) (PO (μ : A ⊗ A ⟶ A) x) = x := fun x ↦ by
    rw [← PO_comp, ax₂_mul, PO_id]
  have f1 : ∀ x, PF (ax₁ A) (PF (fst A A) x) = x := fun x ↦ by rw [← PF_comp, lift_fst, PF_id]
  have f2 : ∀ x, PF (ax₁ A) (PF (snd A A) x) = 0 := fun x ↦ by rw [← PF_comp, lift_snd, PF_one]
  have f3 : ∀ x, PF (ax₂ A) (PF (fst A A) x) = 0 := fun x ↦ by rw [← PF_comp, lift_fst, PF_one]
  have f4 : ∀ x, PF (ax₂ A) (PF (snd A A) x) = x := fun x ↦ by rw [← PF_comp, lift_snd, PF_id]
  have f5 : ∀ x, PF (ax₁ A) (PF (μ : A ⊗ A ⟶ A) x) = x := fun x ↦ by
    rw [← PF_comp, ax₁_mul, PF_id]
  have f6 : ∀ x, PF (ax₂ A) (PF (μ : A ⊗ A ⟶ A) x) = x := fun x ↦ by
    rw [← PF_comp, ax₂_mul, PF_id]
  exact bi_of_pull (μ : A ⊗ A ⟶ A) (fst A A) (snd A A) sAA pAA
    (sum_bijective _ _ (PO (ax₁ A)) (PO (ax₂ A)) o1 o2 o3 o4 zO)
    (sum_bijective _ _ (PF (ax₁ A)) (PF (ax₂ A)) f1 f2 f3 f4 zF)
    (sum_primitive _ _ (PO (ax₁ A)) (PO (ax₂ A)) _ o1 o2 o3 o4 o5 o6 zO)
    (sum_primitive _ _ (PF (ax₁ A)) (PF (ax₂ A)) _ f1 f2 f3 f4 f5 f6 zF)
    (hyp_primitive A sA aO aF)
end GlobalTheory.CompanionTheory.GroupLaw
