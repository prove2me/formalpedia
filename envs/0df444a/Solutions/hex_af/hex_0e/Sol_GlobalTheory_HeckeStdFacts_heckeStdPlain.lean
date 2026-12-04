-- Prove2me | solution 1 for GlobalTheory.HeckeStdFacts.heckeStdPlain
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T20:17:31.429494+00:00
-- url     : https://prove2.me/submissions/b9b91f10-c3f8-41c5-9fa5-265bdd02d1c8

import Mathlib
import Definitions.hex_fe.hex_34.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingSpecNormalisedCharacterEq
import Definitions.hex_68.hex_ff.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverStd
import Definitions.hex_12.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankLeAleph0SmoothIrreducibleUnitaryAdelic
import Definitions.hex_e8.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteDimensionalForms
import Definitions.hex_32.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsIntegerUnitSplitPlaceConjugatePrime
import Definitions.hex_3d.hex_72.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CmFieldAdeleSplitPlaceSupportIntegral
import Definitions.hex_7b.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteRationalConjMemBoundedCompact
import Definitions.hex_d1.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnitaryFiniteAdelesSplitPlaceDecomposition
import Definitions.hex_0e.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SplitPlaceDoubleCosetOperatorsCommuteSpherical
import Definitions.hex_18.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDoubleCosetsDefiniteUnitaryMaximalLevel
import Definitions.hex_3e.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeDoubleCosetOperatorsStandardFacts
import Theorems.hex_0f.hex_a2.Thm_GlobalTheory_HeckeStdFacts_exists_data
import Theorems.hex_7a.hex_a1.Thm_GlobalTheory_HeckeStdFacts_heckeD_type
import Theorems.hex_09.hex_7a.Thm_GlobalTheory_HeckeStdFacts_heckeD_mem
import Theorems.hex_e4.hex_b7.Thm_GlobalTheory_HeckeStdFacts_heckeD_comm
import Theorems.hex_30.hex_7f.Thm_GlobalTheory_HeckeStdFacts_heckeD_lin
import Theorems.hex_33.hex_bb.Thm_GlobalTheory_HeckeStdFacts_heckeD_smul
import Theorems.hex_0c.hex_d8.Thm_GlobalTheory_HeckeStdFacts_q_ne_zero
import Theorems.hex_fb.hex_6c.Thm_GlobalTheory_HeckeStdFacts_not_dvd_q
import Theorems.hex_23.hex_2f.Thm_GlobalTheory_HeckeStdFacts_eigen_integral
import Theorems.hex_cd.hex_57.Thm_Formalism_L2_Col_SplitOff_q_ne_zero
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 NumberField IsDedekindDomain
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.HeckeStdFacts
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ}
local notation3 "L⁺" => maximalRealSubfield L
variable {W : Type} [AddCommGroup W] [Module ℂ W]
namespace GlobalTheory.HeckeStdFacts
theorem _root_.solution : HeckeStdPlain := by
  intro L _ _ _ n a J χ B hN hB s ϖ k hv hϖ _ _
  refine ⟨fun f hf => Submodule.smul_mem _ _ (heckeD_mem hN hB hv hϖ k hf), fun f hf f' hf' c => ?_,
    fun s' ϖ' k' hv' hϖ' _ _ f hf => ?_, fun f hf hf0 μ hμ l hl hs => ?_⟩
  · unfold NG.tN
    rw [heckeD_lin hB hv hϖ k hf hf', smul_add, smul_comm]
  · unfold NG.tN
    rw [heckeD_smul hB hv hϖ k (heckeD_mem hN hB hv' hϖ' k' hf), heckeD_smul hB hv' hϖ' k' (heckeD_mem hN hB hv hϖ k hf),
      heckeD_comm hN hB hv hv' hϖ k hϖ' k' hf, smul_comm]
  · obtain ⟨α, R, -, -, h1, h2⟩ := exists_data (n := n) s ϖ k hϖ
    have hq : (s.q : ℂ) ^ (k * (n - 1)) ≠ 0 := pow_ne_zero _ (by exact_mod_cast q_ne_zero s)
    unfold NG.tN at hμ
    rw [heckeD_type hB hv h1 h2 hf, inv_smul_eq_iff₀ hq, smul_smul] at hμ
    obtain ⟨m, hm⟩ := eigen_integral a.alg s R (fun γ hγ => (h1 γ hγ).1) hf.1 hf0 hμ
    refine ⟨s.q ^ (m + k * (n - 1)), fun h => not_dvd_q s hl hs (hl.dvd_of_dvd_pow h), ?_⟩
    rw [Nat.cast_pow, pow_add, mul_assoc]
    exact hm
end GlobalTheory.HeckeStdFacts
