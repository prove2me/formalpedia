-- Prove2me | solution 1 for GlobalTheory.TateFin.exists_quot_pairing
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T05:18:45.074545+00:00
-- url     : https://prove2.me/submissions/a9ac3520-0fec-442b-a5c0-7c9719442e05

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
import Theorems.hex_6c.hex_de.Thm_GlobalTheory_TateFin_mem_pow_smul_top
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
theorem _root_.solution (T : Submodule O V) (T' : Submodule O V') (m : V →ₗ[LL] V' →ₗ[LL] LL)
    (h : ∀ x ∈ T, ∀ y ∈ T', ∃ a : O, m x y = algebraMap O LL a) {ϖ : O} (hϖ : ϖ ≠ 0) (r : ℕ)
    (S : Submodule O LL) (hS : S = LinearMap.range (Algebra.linearMap O LL)) :
    ∃ β : (T ⧸ (Ideal.span {ϖ ^ r} • ⊤ : Submodule O T)) →+
        (T' ⧸ (Ideal.span {ϖ ^ r} • ⊤ : Submodule O T')) →+ LL ⧸ S,
      ∀ (t : T) (t' : T'), β (Submodule.Quotient.mk t) (Submodule.Quotient.mk t') =
        Submodule.Quotient.mk ((algebraMap O LL ϖ)⁻¹ ^ r * m t t') := by
  let B : T →ₗ[O] T' →ₗ[O] LL ⧸ S := LinearMap.mk₂ O
    (fun t t' => Submodule.Quotient.mk ((algebraMap O LL ϖ)⁻¹ ^ r * m t t'))
    (fun t u t' => by
      rw [Submodule.coe_add, map_add, LinearMap.add_apply, mul_add, Submodule.Quotient.mk_add])
    (fun c t t' => by
      rw [Submodule.coe_smul, ← algebraMap_smul LL c (t : V), map_smul, LinearMap.smul_apply,
        algebraMap_smul, mul_smul_comm, Submodule.Quotient.mk_smul])
    (fun t t' u' => by rw [Submodule.coe_add, map_add, mul_add, Submodule.Quotient.mk_add])
    (fun c t t' => by
      rw [Submodule.coe_smul, ← algebraMap_smul LL c (t' : V'), map_smul,
        algebraMap_smul, mul_smul_comm, Submodule.Quotient.mk_smul])
  let β := LinearMap.liftQ₂ (Ideal.span {ϖ ^ r} • ⊤ : Submodule O T)
    (Ideal.span {ϖ ^ r} • ⊤ : Submodule O T') B
    (fun t ht => LinearMap.ext fun t' => by
      obtain ⟨a, ha⟩ := h _ ((mem_pow_smul_top (LL := LL) T hϖ r t).1 ht) t' t'.2
      rw [map_smul, LinearMap.smul_apply, smul_eq_mul] at ha
      refine (Submodule.Quotient.mk_eq_zero _).2 ?_
      rw [hS, ha]
      exact ⟨a, rfl⟩)
    (fun t' ht' => LinearMap.ext fun t => by
      obtain ⟨a, ha⟩ := h t t.2 _ ((mem_pow_smul_top (LL := LL) T' hϖ r t').1 ht')
      rw [map_smul, smul_eq_mul] at ha
      refine (Submodule.Quotient.mk_eq_zero _).2 ?_
      rw [hS, ha]
      exact ⟨a, rfl⟩)
  exact ⟨AddMonoidHom.mk' (fun x => (β x).toAddMonoidHom) fun x y => by rw [map_add]; rfl,
    fun _ _ => rfl⟩
end GlobalTheory.TateFin
