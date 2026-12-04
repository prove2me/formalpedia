-- Prove2me | solution 1 for GlobalTheory.SW.isSystem_level
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T15:59:55.036521+00:00
-- url     : https://prove2.me/submissions/f9d28768-aeaa-441a-9f1c-0a6a28dc9d5e

import Mathlib
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_e0.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_RelIndexDualSubmoduleInfOfSelfDual
import Definitions.hex_42.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TailSumLtOne
import Definitions.hex_12.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HMatMulVecPerCrd
import Definitions.hex_b3.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_WeilActionPreservesThetaAndInnerProduct
import Definitions.hex_db.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_RationalSchwartzBruhatAlgebraIntegralLinear
import Definitions.hex_a5.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelStructureProperties
import Definitions.hex_62.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelTestFunctionFiniteSumEquivariantStatement
import Definitions.hex_b4.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ThetaTestFunctionNormAndOverlapBoundStatement
import Definitions.hex_2a.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ThetaTestFunctionOverlapEqZeroOutsideLevelStatement
import Definitions.hex_36.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ThetaTestFunctionNoCoinvariantsIsotropicStatement
import Definitions.hex_d7.hex_af.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_AdmissibleDoubledHermitianThetaFamilyStatement
import Definitions.hex_85.hex_31.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HermitianThetaLevelDataFormsSystem
import Theorems.hex_1f.hex_57.Thm_GlobalTheory_SW_RecSys_tail_le
import Theorems.hex_f6.hex_e4.Thm_GlobalTheory_SW_RecSys_norm_eq_one_of_ip
import Theorems.hex_1c.hex_f0.Thm_GlobalTheory_SW_wG_laws
import Theorems.hex_9f.hex_44.Thm_GlobalTheory_T_admissible_doubledHermitianThetaFamily
import Theorems.hex_af.hex_00.Thm_GlobalTheory_T_levelTestFunction_finite_sum_equivariant
import Theorems.hex_a3.hex_34.Thm_GlobalTheory_T_level_structure_properties
import Theorems.hex_ed.hex_1b.Thm_GlobalTheory_T_thetaTestFunction_no_coinvariants_isotropic
import Theorems.hex_bc.hex_40.Thm_GlobalTheory_T_thetaTestFunction_norm_and_overlap_bound
import Theorems.hex_c7.hex_11.Thm_GlobalTheory_T_thetaTestFunction_overlap_eq_zero_outside_level
import Theorems.hex_f8.hex_c2.Thm_ReciprocityTheory_L2DbarEstimates_norm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex NumberField MeasureTheory GlobalTheory GlobalTheory.SW GlobalTheory.ThFr ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate ComplexOrder Real Classical
open GlobalTheory GlobalTheory.SW
open RecSys
namespace GlobalTheory.SW
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ) (X : Data E r) (g : ℕ) (bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ) (idx : Fin g ≃ X.Ψ × Fin r) (n : ℕ), IsSympl X bas → Even n → 4 * (Module.finrank ℚ E * r) + 4 ≤ n → ∀ (D : Level X) (hn : r ≤ n) (M : ℕ), 0 < M → (M : 𝓞 E) ∈ D.𝔪 → ∀ v₀ : Lt E r → TF n g, (∀ L ∈ D.lats, IsVac X bas D.w (tens (stdL E n) (D.sh L)) (v₀ L)) → ∀ μ : GL (Fin r) E → Lt E r → ℂ, (∀ γ ∈ D.grp, ∀ L ∈ D.lats, ∀ k : D.J, D.Red (fun i => (γ : Matrix (Fin r) (Fin r) E) *ᵥ D.β i) k → wG X bas idx γ (v₀ L) = (μ γ L * (D.lam k : ℂˣ)) • v₀ (mapL γ L)) → IsSystem X bas idx M D.grp D.lats (D.phi bas hn v₀) μ := by
  intro E _ _ _ r X g bas idx n hs hn2 hnE D hn M hM0 hMm v₀ hv₀ μ hμ
  obtain ⟨-, -, hgrp, hlats, hlam, -, -⟩ := GlobalTheory.T.level_structure_properties E r X g bas idx n hs hn2 D hn
  have T4 := GlobalTheory.T.levelTestFunction_finite_sum_equivariant E r X g bas idx n hs hn2 D hn M hM0 hMm v₀ hv₀
  have T5 := GlobalTheory.T.thetaTestFunction_norm_and_overlap_bound E r X g bas idx n hs hn2 D hn M hM0 hMm v₀ hv₀
  have hfinQ : Finite (𝓞 E ⧸ D.𝔪) := D.𝔪.finiteQuotientOfFreeOfNeBot D.ne_bot
  have hfinM : Finite (Matrix (Fin r) (Fin r) (𝓞 E ⧸ D.𝔪)) :=
    inferInstanceAs (Finite (Fin r → Fin r → 𝓞 E ⧸ D.𝔪))
  have hcard : 0 < Nat.card D.J := Nat.card_pos
  refine
    { un := fun γ hγ => ((hgrp γ).1 hγ).1
      lat := fun L hL => ⟨hL.1.1, (hlats L hL).2.1⟩
      stab := fun γ hγ L hL => ((hlats L hL).2.2.2 γ hγ).1
      sb := fun L hL Λ hΛ => (T4 L hL Λ hΛ).1
      norm := ⟨(Nat.card D.J : ℝ), by exact_mod_cast hcard,
        fun L hL Λ hΛ => by rw [(T5 L hL Λ hΛ).1, Complex.ofReal_natCast],
        fun L L' => (L'.toAddSubgroup.relIndex L.toAddSubgroup : ℝ) ^ (-(n : ℝ) / 2), 0.65,
        by norm_num, fun L hL L' hL' Λ hΛ => (T5 L hL Λ hΛ).2 L' hL',
        fun L hL => RecSys.tail_le hs hnE D.lats (fun L' hL' => hL'.1) hL⟩
      mu := fun γ hγ L hL => ?_
      supp := fun γ hγ hγ' L hL L' hL' Λ hΛ =>
        GlobalTheory.T.thetaTestFunction_overlap_eq_zero_outside_level E r X g bas idx n hs hn2 D hn M hM0 hMm v₀ hv₀ γ hγ hγ' L hL L' hL' Λ hΛ
      cusp := fun ξ hξ hξ0 L hL Λ hΛ =>
        GlobalTheory.T.thetaTestFunction_no_coinvariants_isotropic E r X g bas idx n hs hn2 D hn M hM0 hMm v₀ hv₀ ξ hξ hξ0 L hL Λ hΛ
      adm := fun L hL L' hL' => GlobalTheory.T.admissible_doubledHermitianThetaFamily E r X g bas idx n hs hn2 D hn M hM0 hMm v₀ hv₀ L hL L' hL' }
  obtain ⟨hun, k, hkJ, hred⟩ := (hgrp γ).1 hγ
  have hmem := ((hlats L hL).2.2.2 γ hγ).1
  have hrel := hμ γ hγ L hL ⟨k, hkJ⟩ hred
  have hvac := hv₀ L hL
  have hvac' := hv₀ _ hmem
  have hip : SW.ip ((μ γ L * ((D.lam ⟨k, hkJ⟩ : ℂˣ) : ℂ)) • v₀ (mapL γ L))
      ((μ γ L * ((D.lam ⟨k, hkJ⟩ : ℂˣ) : ℂ)) • v₀ (mapL γ L)) = 1 := by
    rw [← hrel, ((wG_laws E r X g bas idx n hs hn2 γ hun (v₀ L) hvac.1).2.2.1 (v₀ L) hvac.1).1]
    exact hvac.2.1
  have htn := RecSys.norm_eq_one_of_ip hvac'.1 hvac'.2.1 hip
  have hl := hlam ⟨k, hkJ⟩
  refine ⟨?_, fun Λ hΛ => ?_⟩
  · rw [norm_mul, hl, mul_one] at htn
    exact htn
  · rw [(T4 L hL Λ hΛ).2.2.2 γ hγ ⟨k, hkJ⟩ hred _ htn hrel, mul_inv_cancel_right₀ (Units.ne_zero _)]
end GlobalTheory.SW
