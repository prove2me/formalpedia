-- Prove2me | solution 1 for CompanionTheory.Rg.FlSep.finite_orbits
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T18:04:13.803218+00:00
-- url     : https://prove2.me/submissions/c41b303c-ecde-47b2-9eb4-4b9074228445

import Mathlib
import Definitions.hex_d3.hex_bd.Def_CompanionTheory_RealGroups_UnitaryAdmissibility_ArchimedeanUnitaryDual_StDefinite
import Definitions.hex_80.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsOpenIsCompactLevelOffFinEmpty
import Definitions.hex_8a.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NonarchimedeanGroupOfIsCompactIsOpen
import Definitions.hex_3e.hex_b2.Def_CompanionTheory_RealGroups_UnitaryAdmissibility_ArchimedeanUnitaryDual_ArchimedeanDenseStabilizers_DenseRangeOfNotIsReal
import Definitions.hex_03.hex_63.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalHeightBasePairEqModuleProduct
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_7d.hex_a2.Def_Formalism_LocalToGlobal_IndefiniteReal_CoreTExist
import Definitions.hex_1b.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_PClassDecomp
import Definitions.hex_a2.hex_50.Def_CompanionTheory_RealGroups_UnitaryAdmissibility_ArchimedeanUnitaryDual_ArchimedeanDenseStabilizers_StabOfMemLevelOpen
import Theorems.hex_df.hex_45.Thm_CompanionTheory_Rg_FlSep_mem_orbit_of_eq
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_9c.hex_78.Thm_Formalism_MainNotions_InterlacingSignCuts_PSDK_comap
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact
import Theorems.hex_f7.hex_d4.Thm_GlobalTheory_AutMult_Contains_of_injective
import Theorems.hex_5d.hex_19.Thm_GlobalTheory_SmGL_IsSubquotient_of_injective
import Theorems.hex_26.hex_53.Thm_P2M_Formalism_MainNotions_BridgeLemma__c3eqv_Carry_symm_8d5f0ee26747


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU
open scoped TensorProduct Matrix Pointwise
noncomputable section
open CompanionTheory CompanionTheory.Rg CompanionTheory.Rg.FlSep
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E)
variable {σ J}
namespace CompanionTheory.Rg.FlSep
theorem _root_.solution {v : HeightOneSpectrum (𝓞 F)} {K : Subgroup (GLoc σ J v)} {W : Subgroup (GAd σ J)}
    (hW : W ≤ K.comap (proj σ J v)) {T : Finset (GAd σ J)}
    (hT : ∀ x, ∃ (γ : GRat σ J), ∃ a ∈ T, ∃ w ∈ W, x = ratEmb σ J γ * a * w) :
    Finite (MulAction.orbitRel.Quotient (ratGroup σ J v W) (GLoc σ J v ⧸ K)) := by
  choose c a ha w hw e using hT
  let Φ : MulAction.orbitRel.Quotient (ratGroup σ J v W) (GLoc σ J v ⧸ K) → T :=
    fun q => ⟨a (emb σ J v (Quotient.out q).out), ha _⟩
  refine Finite.of_injective Φ fun q q' hq => ?_
  have h1 : a (emb σ J v (Quotient.out q).out) = a (emb σ J v (Quotient.out q').out) := congrArg Subtype.val hq
  have e' := e (emb σ J v (Quotient.out q').out)
  rw [← h1] at e'
  obtain ⟨x, hx, k, hk, hxk⟩ := mem_orbit_of_eq hW (hw _) (hw _) (e (emb σ J v (Quotient.out q).out)) e'
  have h2 : (⟨x, hx⟩ : ratGroup σ J v W) • (Quotient.out q) = Quotient.out q' := by
    conv_lhs => rw [← QuotientGroup.out_eq' (Quotient.out q)]
    conv_rhs => rw [← QuotientGroup.out_eq' (Quotient.out q')]
    show ((x * (Quotient.out q).out : GLoc σ J v) : GLoc σ J v ⧸ K) = _
    rw [hxk]
    exact QuotientGroup.mk_mul_of_mem _ hk
  rw [← Quotient.out_eq' q, ← Quotient.out_eq' q']
  have h3 : Quotient.out q' ∈ MulAction.orbit (ratGroup σ J v W) (Quotient.out q) := ⟨⟨x, hx⟩, h2⟩
  exact (Quotient.eq''.2 (MulAction.orbitRel_apply.2 h3)).symm
end CompanionTheory.Rg.FlSep
