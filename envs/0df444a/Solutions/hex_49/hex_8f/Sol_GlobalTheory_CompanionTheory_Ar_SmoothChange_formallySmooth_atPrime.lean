-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.SmoothChange.formallySmooth_atPrime
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T15:16:13.106131+00:00
-- url     : https://prove2.me/submissions/3a0b98dc-0cba-4dd8-8057-f41d75a3098d

import Mathlib
import Definitions.hex_bf.hex_f0.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EmbedsGeneric
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_eb.hex_ac.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IntegralClosureHeightEqOneOfLiesOver
import Definitions.hex_b2.hex_f7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_GoodOrigin
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_97.hex_d7.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_FlatLineGenerator
import Definitions.hex_99.hex_a0.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_CardComapMulFinsumEqFinsumFibres
import Definitions.hex_eb.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PrimeChartExistsUniquePointStatement
import Definitions.hex_9e.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtIffChartLocalizationStatement
import Definitions.hex_9a.hex_72.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapStalkMap
import Definitions.hex_82.hex_51.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordsCompatibleAlongMap
import Theorems.hex_5c.hex_d6.Thm_GlobalTheory_CompanionTheory_Ar_SmoothChange_formallySmooth_of_mem_iff
import Theorems.hex_b7.hex_6b.Thm_GlobalTheory_CompanionTheory_Ar_SmoothChange_formallySmooth_atPrime_of_mem_iff
import Theorems.hex_84.hex_a0.Thm_GlobalTheory_CompanionTheory_Ar_SmoothChange_chQ_mem_regAt
import Theorems.hex_ce.hex_40.Thm_GlobalTheory_CompanionTheory_Ar_SmoothChange_mem_regAt_iff
import Theorems.hex_93.hex_5c.Thm_GlobalTheory_CompanionTheory_Ar_SmoothChange_exists_prime_of_point
import Theorems.hex_c2.hex_27.Thm_GlobalTheory_CompanionTheory_Ar_SmoothChange_exists_point_of_prime
import Theorems.hex_77.hex_4d.Thm_GlobalTheory_CompanionTheory_Ar_SmoothChange_exists_image_genFib
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_9e.hex_2f.Thm_GlobalTheory_CompanionTheory_Ar_CptModel_mem_regAt_iff
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_88.hex_6d.Thm_P2M_UpperTheory_Reformulated_B_DYla1_main__4c524b73bdcb
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AugCot.baseChangeAug_tmul
attribute [local simp] GlobalTheory.AugCot.baseChangeEquiv_tmul_d
attribute [local simp] GlobalTheory.AugCot.mvPolynomialBasis_apply
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.PDiv.digit_zero
attribute [local simp] GlobalTheory.PDiv.muChar_muT
attribute [local simp] GlobalTheory.PDivGroup.muLieGen_dlogT
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.SmoothChange
variable {Ω : Type} [Field Ω] [CharZero Ω] {X₁ X₂ : Scheme.{0}}
namespace GlobalTheory.CompanionTheory.Ar.SmoothChange
theorem _root_.solution {κ₁ κ₂ : Type} {x₁ : κ₁ → Ω} {x₂ : κ₂ → Ω}
    {ξ₁ : Spec (CommRingCat.of Ω) ⟶ X₁} {ξ₂ : Spec (CommRingCat.of Ω) ⟶ X₂} {g : X₂ ⟶ X₁}
    (tie₁ : CoordTie ℤ ξ₁ x₁) (tie₂ : CoordTie ℤ ξ₂ x₂) (dom : Dominates ξ₂ ξ₁ g (RingHom.id Ω))
    (sm : ∀ c, x₁ c ≠ 0 → Algebra.FormallySmooth ℚ (chRing ℚ x₁ c))
    (iso : ∀ q ∈ genFib ξ₁, IsoAt ξ₂ g (RingHom.id Ω) q) {c : κ₂} (hc : x₂ c ≠ 0)
    (P : Ideal (chRing ℚ x₂ c)) [P.IsPrime] : Algebra.FormallySmooth ℚ (Localization.AtPrime P) := by
  obtain ⟨p, hpc, hpg, hpu⟩ := exists_point_of_prime tie₂ hc P
  obtain ⟨q, hq, hqg⟩ := exists_image_genFib tie₂.gen dom p hpg
  obtain ⟨c', hc'⟩ := tie₁.cover q
  have hreg : regAt ξ₂ p = regAt ξ₁ q := by simpa using (iso q hqg).2 p hq
  obtain ⟨P₁, hP₁, hu₁⟩ := exists_prime_of_point tie₁ hc' hqg
  let L : Subalgebra ℚ Ω := regAlg ξ₁ q fun r => chQ_mem_regAt tie₁ hc' hqg (Subalgebra.algebraMap_mem _ r)
  have hL : ∀ a, a ∈ L ↔ a ∈ regAt ξ₁ q := fun _ => Iff.rfl
  haveI := sm c' hc'.1
  haveI : Algebra.FormallySmooth ℚ L := by
    refine formallySmooth_of_mem_iff (chRing ℚ x₁ c') L (fun a ha => chQ_mem_regAt tie₁ hc' hqg ha) P₁ fun a => ?_
    rw [hL, mem_regAt_iff tie₁ hc' hqg]
    constructor
    · rintro ⟨s, hs, hu, hsa⟩
      exact ⟨⟨s, hs⟩, (hu₁ _).2 hu, hsa⟩
    · rintro ⟨s, hs, hsa⟩
      exact ⟨s, s.2, (hu₁ s).1 hs, hsa⟩
  refine formallySmooth_atPrime_of_mem_iff (chRing ℚ x₂ c) L
    (fun a ha => (hL a).2 (hreg ▸ chQ_mem_regAt tie₂ hpc hpg ha)) P fun a => ?_
  rw [hL, ← hreg, mem_regAt_iff tie₂ hpc hpg]
  constructor
  · rintro ⟨s, hs, hu, hsa⟩
    exact ⟨⟨s, hs⟩, (hpu _).2 hu, hsa⟩
  · rintro ⟨s, hs, hsa⟩
    exact ⟨s, s.2, (hpu s).1 hs, hsa⟩
end GlobalTheory.CompanionTheory.Ar.SmoothChange
