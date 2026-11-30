-- Prove2me | solution 1 for GlobalTheory.SelObstruction.inf_mem_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T04:20:34.722313+00:00
-- url     : https://prove2.me/submissions/7689aed4-3f19-45e5-b220-9bb4e91c88a6

import Mathlib
import Definitions.hex_27.hex_52.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_H1MapSubgroup
import Definitions.hex_27.hex_21.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__PoitouTateNineTermTransgressionZeroApply_433ca0b5d42a991a
import Definitions.hex_21.hex_6c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__CohDimTwoLocalOfLocalFiniteness_b2c2e165733ad400
import Definitions.hex_6b.hex_81.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ContinuousCycMod_abd9886c27059cc0
import Definitions.hex_ab.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalConditionAboveLCoeffMapFunctorial
import Definitions.hex_5f.hex_33.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalConditionAboveLSaturatedOfSelmerSetup
import Definitions.hex_79.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SelmerFunctorLeftExactTorsionCoefficients
import Definitions.hex_48.hex_96.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RepOnEqOfEqOne
import Definitions.hex_ff.hex_68.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GlobalEulerChar
import Definitions.hex_82.hex_51.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptySubquotEquiv
import Definitions.hex_37.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_H0TwDualEqZero
import Definitions.hex_03.hex_78.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SelAllLeInf
import Definitions.hex_bd.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqZeroOfComm
import Definitions.hex_52.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalDegreeSum
import Definitions.hex_79.hex_30.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SelmerObstructionLeResidualSelmerSimpleExtension
import Theorems.hex_ba.hex_59.Thm_GlobalTheory_SelObstruction_ine_le_NS
import Theorems.hex_9c.hex_9c.Thm_GlobalTheory_SelLeftExact_mem_selAll_bkCond
import Theorems.hex_0d.hex_df.Thm_GlobalTheory_SelLeftExact_mk_eq_zero_iff
import Theorems.hex_d0.hex_1b.Thm_ReciprocityTheory_Gal_continuous_toGS
import Theorems.hex_7a.hex_cd.Thm_ReciprocityTheory_Gal_mem_Sel
import Theorems.hex_c4.hex_e9.Thm_Reformulated_AutPerF_Bst_mk_eq_zero_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys GlobalTheory.SelFun GlobalTheory.Published
open GlobalTheory GlobalTheory.SelObstruction
open GlobalTheory.SelLeftExact
variable {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
  (l : ℕ) {Λ M : Type} [CommRing Λ] [AddCommGroup M] [Module Λ M] [TopologicalSpace M] [DiscreteTopology M]
variable {S : Finset (HeightOneSpectrum (𝓞 F))} (A : Formalism.GaloisCohomology.Places F Ω) {Sig : Set (HeightOneSpectrum (𝓞 F))}
  (hS : ∀ v, v ∈ S ↔ ((l : ℕ) : 𝓞 F) ∈ v.asIdeal ∨ v ∈ Sig)
  (ρ : Representation Λ (GS Ω (S : Set (HeightOneSpectrum (𝓞 F)))) M)
  (L : ∀ v, Submodule Λ (H1 ((ρ.comp (toGS Ω _)).comp (Dec (F := F) (A.1 v)).subtype)))
omit [IsAlgClosure F Ω]
include hS
namespace GlobalTheory.SelObstruction
theorem _root_.solution (x : H1 ρ) :
    resH1 ρ (toGS Ω _) (continuous_toGS Ω _) x ∈
        Formalism.GaloisCohomology.SelAll (ρ.comp (toGS Ω _)) A (Formalism.GaloisCohomology.bkCond (ρ.comp (toGS Ω _)) A l Sig L) ↔
      x ∈ Sel ρ (locAb l S A) (continuous_locAb l S A) fun v => L v.1 := by
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  refine (mem_selAll_bkCond _ _ _ _ _ _).trans (Iff.trans ?_ (mem_Sel ρ (locAb l S A) (continuous_locAb l S A) _ _).symm)
  refine ⟨fun h v => h.1 v.1 v.2, fun h => ⟨fun v hv => h ⟨v, hv⟩, fun v hv hv' => ?_⟩⟩
  refine (mk_eq_zero_iff _ (restrictCocycles1 _ _ continuous_subtype_val (restrictCocycles1 _ _ continuous_subtype_val
    (restrictCocycles1 ρ (toGS Ω _) (continuous_toGS Ω _) z)))).2 ⟨0, fun g => ?_⟩
  have h1 : toGS Ω (S : Set (HeightOneSpectrum (𝓞 F))) (g.1.1 : G F Ω) = 1 :=
    (QuotientGroup.eq_one_iff _).2 (ine_le_NS (fun h => ((hS v).1 h).elim hv hv') (A.2 v) g.2)
  have h2 : z.1 1 = 0 := by
    have := z.2.2 1 1
    rw [one_mul, map_one] at this
    exact left_eq_add.1 this
  rw [map_zero, sub_zero, ← h2, ← h1]
  rfl
end GlobalTheory.SelObstruction
