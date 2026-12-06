-- Prove2me | solution 2 for PositivityTheory.Pf1.CLGD.K.CyclicCMExtension.fix_of_mem_dec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T23:39:50.581414+00:00
-- url     : https://prove2.me/submissions/0d22911c-364a-49d2-8f03-13c74e1f19c2

import Mathlib
import Definitions.hex_1a.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ChebotarevDegreeOneStatement
import Definitions.hex_6e.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WeilGroupAtPlaceDenseInDecompositionGroupStatement
import Definitions.hex_ce.hex_be.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_WeilGroupRestriction_IwahoriCompatibilityOfChains
import Definitions.hex_02.hex_e6.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_WeilGroupRestriction_CyclicCMExtension
import Theorems.hex_15.hex_f8.Thm_PositivityTheory_Pf1_CLGD_K_CyclicCMExtension_eq_on_of_not_fix
import Theorems.hex_67.hex_be.Thm_PositivityTheory_Pf1_CLGD_K_CyclicCMExtension_isPlaceOver_under
import Theorems.hex_45.hex_f5.Thm_PositivityTheory_Pf1_CLGD_K_CyclicCMExtension_smul_valuation_lt_one_iff
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_16.hex_d1.Thm_GlobalTheory_QNorm_IsQuad_finrank_eq_two
import Theorems.hex_1d.hex_72.Thm_ReciprocityTheory_Gal_eq_of_isPlaceOver
import Theorems.hex_a3.hex_17.Thm_ReciprocityTheory_Gal_exists_isPlaceOver
import Theorems.hex_08.hex_f8.Thm_ReciprocityTheory_Gal_exists_smul_eq_of_isPlaceOver
import Theorems.hex_63.hex_9c.Thm_ReciprocityTheory_Gal_smul_valuation_lt_one_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial
open GlobalTheory GlobalTheory.GalOfCusp GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.LocGL GlobalTheory.Pst GlobalTheory.UnitaryBC GlobalTheory.HeckeGal Neutral.B1 Formalism.L2.Host Formalism.MainNotions.N
open PositivityTheory.Pf1.CLGD.DescRes
open scoped Pointwise
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.Pf1 PositivityTheory.Pf1.CLGD PositivityTheory.Pf1.CLGD.K PositivityTheory.Pf1.CLGD.K.CyclicCMExtension
open ComplexConjugate
namespace PositivityTheory.Pf1.CLGD.K.CyclicCMExtension
theorem _root_.solution {E Ω : Type} [Field E] [NumberField E] [IsCMField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
    {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} (h : IsPlaceOver A w) (hs : IsSplitAt w)
    (g : Ω ≃ₐ[maximalRealSubfield E] Ω) (hg : g ∈ Dec (F := maximalRealSubfield E) A) (e : E) :
    g (algebraMap E Ω e) = algebraMap E Ω e := by
  classical
  let F := maximalRealSubfield E
  have : IsAlgClosure F Ω := IsAlgClosure.ofAlgebraic F E Ω
  have h2 : Module.finrank F E = 2 := Algebra.IsQuadraticExtension.finrank_eq_two F E
  by_contra hne
  obtain ⟨u, hu, huw⟩ := hs
  obtain ⟨Au, hAu⟩ := exists_isPlaceOver Ω u
  have hA' : IsPlaceOver A (w.under (𝓞 F)) := isPlaceOver_under h
  have hAu' : IsPlaceOver Au (w.under (𝓞 F)) := huw ▸ isPlaceOver_under hAu
  obtain ⟨τ, hτ⟩ := exists_smul_eq_of_isPlaceOver hA' hAu'
  have hmove : ∃ e : E, g (algebraMap E Ω e) ≠ algebraMap E Ω e := ⟨e, hne⟩
  have key : ∀ x : E, A.valuation (τ⁻¹ (algebraMap E Ω x)) < 1 ↔ A.valuation (algebraMap E Ω x) < 1 := by
    intro x
    by_cases hτE : ∀ e : E, τ⁻¹ (algebraMap E Ω e) = algebraMap E Ω e
    · rw [hτE x]
    · push Not at hτE
      rw [eq_on_of_not_fix h2 hτE hmove x]
      exact valuation_apply_lt_one_iff hg _
  apply hu
  refine eq_of_isPlaceOver hAu ?_
  intro x
  rw [← hτ, smul_valuation_lt_one_iff, key]
  exact h x
end PositivityTheory.Pf1.CLGD.K.CyclicCMExtension
