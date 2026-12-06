-- Prove2me | solution 1 for GlobalTheory.FockDensity.dense_words
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-05T19:46:57.944506+00:00
-- url     : https://prove2.me/submissions/25a0c41c-7416-43d6-88bb-89ba510fe8bd

import Mathlib
import Definitions.hex_9c.hex_88.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsVacFOfIsVacVec
import Definitions.hex_3a.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_LowVanishFockOfLowVanish
import Definitions.hex_fa.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralEqOfNorms
import Definitions.hex_31.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FderivCompress
import Definitions.hex_45.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeisenbergSmoothVectorDerivativeCalculus
import Definitions.hex_fe.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfPderivStable
import Definitions.hex_1b.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NormCreationAnnihilationWordLeNumberOperatorPowStatement
import Definitions.hex_fa.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeylNumberOperatorCommutationStatement
import Definitions.hex_89.hex_57.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PowSubCreationVacuumFockBoundStatement
import Definitions.hex_b0.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EqZeroAtOneOfIteratedDerivsVanishOfGrowthStatement
import Definitions.hex_2f.hex_87.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_VacuumProjectorRangeAnnihilatedStatement
import Definitions.hex_35.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsEuclideanCoordsHermitianCartanInvolutionStatement
import Definitions.hex_74.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockCreationPreservesFockVectorsTwoFramesStatement
import Definitions.hex_9c.hex_34.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockVectorsOverVacuaDenseThetaFunctions
import Theorems.hex_5a.hex_ec.Thm_GlobalTheory_FockDensity_coe_cE
import Theorems.hex_72.hex_1f.Thm_GlobalTheory_FockDensity_aE_eq_zero
import Theorems.hex_87.hex_0c.Thm_GlobalTheory_FockDensity_dense_zero
import Theorems.hex_db.hex_8f.Thm_GlobalTheory_FockDensity_exists_preimage
import Theorems.hex_bb.hex_29.Thm_GlobalTheory_FockDensity_exists_number
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_a5.hex_de.Thm_Formalism_MainNotions_UnusedSlot33_HK_span_le
import Theorems.hex_5b.hex_ff.Thm_GlobalTheory_Ker_ScalarProduct_BM_add_smul
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FockDensity
open MeasureTheory Complex Matrix GlobalTheory.RealWeil GlobalTheory.Mem.Lift GlobalTheory.Size
open scoped RealInnerProductSpace Real ENNReal
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] [CompleteSpace B] {J : V ≃ₗᵢ[ℝ] V}
  {ρ : V → B →L[ℂ] B} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {Φ : B →L[ℂ] H}
  {S : Submodule ℂ B}
set_option linter.unusedSectionVars false
variable (hJ : ∀ x, J (J x) = -x) (h : IsHeis (omJ J) ρ) (hΦ : ∀ v f, ‖Φ (ρ v f)‖ = ‖Φ f‖)
  (hS : ∀ f ∈ S, Sm ρ f) (hD : ∀ v, ∀ f ∈ S, dH ρ v f ∈ S)
include hJ hΦ hS hD
namespace GlobalTheory.FockDensity
theorem _root_.solution (hρ : ∀ w, ∀ f ∈ S, ρ w f ∈ S) (hP : ∀ f ∈ S, proj h f ∈ S) (F : Submodule ℂ B)
    (hF0 : ∀ f ∈ S, (∀ z, dH ρ z f + I • dH ρ (J z) f = 0) → f ∈ F)
    (hF : ∀ z, ∀ f ∈ S, f ∈ F → dH ρ z f - I • dH ρ (J z) f ∈ F) {ι : Type} [Fintype ι] (u : ι → V) (d : ℕ)
    {f : B} (hf : f ∈ S) {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∃ g ∈ F, g ∈ S ∧ wordSum (fun i => dH ρ (u i)) (fun x => ‖Φ x‖ₑ) d (f - g) < δ := by
  obtain ⟨M, m1, m2, C, c0, c1⟩ := exists_number hJ h hΦ hS hD u d
  have k2 := exists_preimage M (r := 8 * π) (by positivity) (fun g => g.1 ∈ F) d
  generalize hK : Submodule.span ℂ {g : S | g.1 ∈ F ∧ ∃ n : ℕ, M g = (((n + 1) * (8 * π) : ℝ) : ℂ) • g} = K at k2
  have k3 : K ≤ F.comap S.subtype := hK ▸ Submodule.span_le.2 fun g hg => hg.1
  have k4 : ∀ z, K ≤ K.comap (cE J hS hD z) := fun z => by
    subst hK
    refine Submodule.span_le.2 fun g hg => Submodule.mem_comap.2 (Submodule.subset_span ?_)
    obtain ⟨n, hn⟩ := hg.2
    refine ⟨by rw [coe_cE]; exact hF z _ g.2 hg.1, n + 1, ?_⟩
    rw [← Module.End.mul_apply, m2, Module.End.mul_apply, LinearMap.add_apply, hn, LinearMap.smul_apply,
      Module.End.one_apply, ← add_smul, map_smul]
    congr 1
    push_cast
    ring
  have k5 : ∀ v, (∀ z, aE J hS hD z v = 0) → v ∈ K := fun v hv =>
    hK ▸ Submodule.subset_span ⟨hF0 _ v.2 fun z => (aE_eq_zero hS hD z v).1 (hv z), 0, by
      rw [m1 v hv, Nat.cast_zero, zero_add, one_mul]⟩
  obtain ⟨ε, hε, hε'⟩ := ENNReal.exists_nnreal_pos_mul_lt c0 hδ.ne'
  obtain ⟨g, hg, hd⟩ := dense_zero hJ h hΦ hS hD hρ hP K (fun z x hx => k4 z hx) k5 ((M ^ d) ⟨f, hf⟩) (δ := ε) hε
  obtain ⟨g', hg', rfl⟩ := k2 g hg
  have c2 := c1 (⟨f, hf⟩ - g')
  rw [map_sub (M ^ d), Submodule.coe_sub, Submodule.coe_sub, mul_comm] at c2
  refine ⟨g', k3 hg', g'.2, c2.trans_lt (lt_of_le_of_lt ?_ hε')⟩
  refine mul_le_mul_left ?_ _
  rw [← ofReal_norm_eq_enorm, ← ENNReal.ofReal_coe_nnreal]
  exact ENNReal.ofReal_le_ofReal hd.le
end GlobalTheory.FockDensity
