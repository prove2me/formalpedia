-- Prove2me | solution 1 for GlobalTheory.Cyc.DiffSmall.exists_generator
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-25T14:25:52.316804+00:00
-- url     : https://prove2.me/submissions/d4e4dff7-07b9-4eb6-ace9-01bd62e33df3

import Mathlib
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_4c.hex_56.Def_Formalism_LocalToGlobal_ProjectiveLattices_AvMono
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_96.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDiscreteValuationRingIntegralClosurePadicInt
import Definitions.hex_0c.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsCycCycChar
import Definitions.hex_29.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicCharacterPadicBasicProperties
import Definitions.hex_68.hex_13.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankCyclotomicExtAndCyclotomicCharSurjectiveStatement
import Definitions.hex_f7.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegersEqSumZetaPowStatement
import Definitions.hex_a8.hex_96.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsTraceNormGe
import Theorems.hex_57.hex_32.Thm_Formalism_L2_Pj_AvAlg_exists_adjoin_eq_top
import Theorems.hex_88.hex_91.Thm_GlobalTheory_mem_integralClosure_padicInt_iff
import Theorems.hex_a8.hex_f7.Thm_ReciprocityTheory_ChartRestriction_G_T0_FiniteAlgebraLocalCompletion_cl_faithful
import Theorems.hex_0a.hex_95.Thm_ReciprocityTheory_ChartRestriction_G_T0_FiniteAlgebraLocalCompletion_cl_isLocalHom


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.Cyc Polynomial
noncomputable section
open GlobalTheory GlobalTheory.Cyc
open GlobalTheory.Cyc.DiffSmall
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.Cyc.DiffSmall
theorem _root_.solution (E : IntermediateField ℚ_[l] (Om l)) [FiniteDimensional ℚ_[l] E] :
    ∃ x ∈ E, ‖x‖ ≤ 1 ∧ ∀ z ∈ E, ‖z‖ ≤ 1 → ∃ p : ℤ_[l][X], aeval x p = z := by
  haveI := ReciprocityTheory.ChartRestriction.G.T0.FiniteAlgebraLocalCompletion.cl_faithful ℤ_[l] ℚ_[l] E
  haveI := ReciprocityTheory.ChartRestriction.G.T0.FiniteAlgebraLocalCompletion.cl_isLocalHom ℤ_[l] E
  have : Finite (IsLocalRing.ResidueField ℤ_[l]) :=
    Finite.of_equiv _ (PadicInt.residueField (p := l)).toEquiv.symm
  obtain ⟨θ, hθ⟩ : ∃ θ : integralClosure ℤ_[l] E, Algebra.adjoin ℤ_[l] {θ} = ⊤ :=
    Formalism.L2.Pj.AvAlg.exists_adjoin_eq_top (FaithfulSMul.algebraMap_injective _ _)
  refine ⟨((θ : E) : Om l), (θ : E).2, (mem_integralClosure_padicInt_iff E _).1 θ.2, fun z hz hn => ?_⟩
  have hm : (⟨⟨z, hz⟩, (mem_integralClosure_padicInt_iff E _).2 hn⟩ : integralClosure ℤ_[l] E) ∈
      Algebra.adjoin ℤ_[l] {θ} := by rw [hθ]; trivial
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hm
  obtain ⟨p, hp⟩ := hm
  refine ⟨p, ?_⟩
  let φ : integralClosure ℤ_[l] E →ₐ[ℤ_[l]] Om l :=
    (E.val.restrictScalars ℤ_[l]).comp (integralClosure ℤ_[l] E).val
  have := congrArg φ hp
  rw [show (aeval θ).toRingHom p = aeval θ p from rfl, ← aeval_algHom_apply] at this
  exact this
end GlobalTheory.Cyc.DiffSmall
