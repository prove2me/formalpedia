-- Prove2me | solution 1 for GlobalTheory.Shares.Model.exampleEvaluation_span_univ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T20:27:08.457285+00:00
-- url     : https://prove2.me/submissions/67468dac-8491-4b67-8684-22d0954a4c33

import Mathlib
import Definitions.hex_8d.hex_da.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_Generic
import Definitions.hex_7f.hex_4f.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_NotJInjRdOfConst
import Definitions.hex_4d.hex_15.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspMulOf
import Definitions.hex_b8.hex_49.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFormDegreeLeHilbertDegreeEvalNeZero
import Definitions.hex_3f.hex_44.Def_Development_AbelianVarietyTheory_Counterexamples_UpperHalfSurvey_SumPnormMonAll
import Definitions.hex_7c.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_ArchAtEmptyOfRhoZero
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Shares GlobalTheory.Shares.Model
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.Gaps.EtaleWeightGaps
open Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.RunIn
open MvPolynomial
variable {D : D7} (B₀ : WeightFamilies.Prov D)
variable {B₀} {P : ModuliIntegralCharts.Prov D} {j : ℕ} (X₀ : PJ D B₀ P j) (hj : InR D j)
variable {K : Type} [Field K] (σ : K →+* ℂ)
namespace GlobalTheory.Shares.Model
theorem _root_.solution (σ : B₀.KO →+* ℂ) (u : WeightFamilies.Wt D j) :
    (exampleEvaluation X₀ hj σ).sp u Set.univ = (homogeneousSubmodule _ ℂ (u.n / 2)).map (fn _).toLinearMap := by
  apply le_antisymm
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨F, -, rfl⟩
    exact ⟨_, IsHomogeneous.map (cutR_le (hC B₀) j u F.2) σ, (evalEmbedding_single σ (deg u) F.1).symm⟩
  · rintro _ ⟨q, hq, rfl⟩
    change fn _ q ∈ _
    rw [q.as_sum, map_sum]
    refine Submodule.sum_mem _ fun β hβ => ?_
    have hd : β.degree = u.n / 2 := by
      by_contra hc
      exact (mem_support_iff.1 hβ) (IsHomogeneous.coeff_eq_zero hq hc)
    have hm : (monomial β (1 : B₀.KO)) ∈ cutR (hC B₀) j u := by
      rw [cutR_eq _ hj]; exact isHomogeneous_monomial _ hd
    have : fn _ (monomial β (coeff β q)) = coeff β q • fn _ (MvPolynomial.map σ (monomial β 1)) := by
      rw [← map_smul, map_monomial, map_one, smul_monomial, smul_eq_mul, mul_one]
    have h2 : fn _ (MvPolynomial.map σ (monomial β 1)) ∈ (exampleEvaluation X₀ hj σ).sp u Set.univ :=
      Submodule.subset_span ⟨⟨_, hm⟩, trivial, evalEmbedding_single σ (deg u) _⟩
    rw [this]
    exact ((exampleEvaluation X₀ hj σ).sp u Set.univ).smul_mem (coeff β q) h2
end GlobalTheory.Shares.Model
