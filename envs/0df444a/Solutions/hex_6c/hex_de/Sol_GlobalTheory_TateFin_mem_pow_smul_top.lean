-- Prove2me | solution 1 for GlobalTheory.TateFin.mem_pow_smul_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T05:54:28.63455+00:00
-- url     : https://prove2.me/submissions/7b27a981-7311-4b67-b29b-d5c2606d70e0

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_e3.hex_bb.Def_Formalism_SharpRestriction_LevelLetterCocycles_RamificationTwoAndConjugationAtQAndD
import Definitions.hex_03.hex_42.Def_ReciprocityTheory_NeutralLocalFields_LocalFieldComparison_Transport
import Definitions.hex_1e.hex_84.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_H2EquivOfTorsionCharacter
import Definitions.hex_f0.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoefficientRingIntegersCompactAdicProperties
import Definitions.hex_74.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TatePairingLatticeQuotientsNondegenerate
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_87.hex_ea.Thm_Reformulated_AutPerF_PFlat_coe_smul
import Theorems.hex_e3.hex_90.Thm_Reformulated_AutPerF_tateModule_coe_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TateFin
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct Module
variable {LL : Type} [Field LL] {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [Algebra O LL] [IsFractionRing O LL]
  {V : Type} [AddCommGroup V] [Module LL V] [Module O V] [IsScalarTower O LL V]
  {V' : Type} [AddCommGroup V'] [Module LL V'] [Module O V'] [IsScalarTower O LL V']
omit [IsDiscreteValuationRing O]
namespace GlobalTheory.TateFin
theorem _root_.solution (T : Submodule O V) {ϖ : O} (hϖ : ϖ ≠ 0) (r : ℕ) (t : T) :
    t ∈ (Ideal.span {ϖ ^ r} • ⊤ : Submodule O T) ↔ (algebraMap O LL ϖ)⁻¹ ^ r • (t : V) ∈ T := by
  have hπ : algebraMap O LL ϖ ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective O LL)).2 hϖ
  rw [Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists]
  constructor
  · rintro ⟨y, -, rfl⟩
    rw [Submodule.coe_smul, ← algebraMap_smul LL (ϖ ^ r), smul_smul, map_pow, ← mul_pow, inv_mul_cancel₀ hπ,
      one_pow, one_smul]
    exact y.2
  · intro h
    refine ⟨⟨_, h⟩, trivial, Subtype.ext ?_⟩
    rw [Submodule.coe_smul, ← algebraMap_smul LL, smul_smul, map_pow, ← mul_pow, mul_inv_cancel₀ hπ,
      one_pow, one_smul]
end GlobalTheory.TateFin
