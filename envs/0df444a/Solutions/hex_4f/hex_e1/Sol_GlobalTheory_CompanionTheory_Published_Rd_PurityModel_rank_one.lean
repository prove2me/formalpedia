-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Published.Rd.PurityModel.rank_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T15:46:36.161313+00:00
-- url     : https://prove2.me/submissions/52435d2f-8cd0-47bd-a31d-e8539bd3a810

import Mathlib
import Definitions.hex_4b.hex_32.Def_Development_AutomorphicSpectrum_PublishedTheorems_PublishedGlobalResults_RegularAlgebraicPurity
import Definitions.hex_93.hex_34.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__IsCohomologicalRankOne_85e334ea0c655683
import Definitions.hex_6a.hex_66.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsEqMulMultOfUnits
import Definitions.hex_f1.hex_fc.Def_Development_AutomorphicSpectrum_PublishedTheorems_PublishedGlobalResults_HasInfCharOfIsRegAlg
import Theorems.hex_a6.hex_17.Thm_GlobalTheory_CompanionTheory_Published_Rd_PurityModel_hecke_pure
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_e9.hex_dc.Thm_GlobalTheory_CuspRep_RankOne_exists_eq_twist
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_93.hex_bc.Thm_GlobalTheory_RegAlgPurityModel_isCohomological_rank_one
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Topology Neutral.B1 Formalism.L2.Host GlobalTheory.CuspRep GlobalTheory.GKCoh
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Published GlobalTheory.CompanionTheory.Published.Rd GlobalTheory.CompanionTheory.Published.Rd.PurityModel
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E]
namespace GlobalTheory.CompanionTheory.Published.Rd.PurityModel
theorem _root_.solution (π : CuspSub E 1) (hr : (CG.mk π).IsRegAlg) :
    (∃ w₀ : ℤ, ∀ τ : E →+* ℂ,
      (CG.mk π).infChar ((starRingEnd ℂ).comp τ) = ((CG.mk π).infChar τ).map fun z => (w₀ : ℂ) - z) ∧
    IsCohomological π := by
  refine ⟨?_, GlobalTheory.RegAlgPurityModel.isCohomological_rank_one π hr⟩
  obtain ⟨χ, rfl⟩ := RankOne.exists_eq_twist π
  choose n hn using (CG.isRegAlg_ofChar χ).1 hr
  obtain ⟨w₀, hw⟩ := hecke_pure χ n hn
  refine ⟨w₀, fun τ => ?_⟩
  change (CG.ofChar χ).infChar (ComplexEmbedding.conjugate τ) = ((CG.ofChar χ).infChar τ).map _
  rw [CG.infChar_ofChar, CG.infChar_ofChar, Multiset.map_singleton, hn, hn, ← hw τ]
  congr 1; push_cast; ring
end GlobalTheory.CompanionTheory.Published.Rd.PurityModel
