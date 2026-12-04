-- Prove2me | solution 1 for GlobalTheory.ConsEveryFamilyWild.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T01:16:05.338909+00:00
-- url     : https://prove2.me/submissions/ddfbec6c-3b77-4897-bfa1-136cd1c4c394

import Mathlib
import Definitions.hex_99.hex_56.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsWildInertiaCyclotomicElement
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_88.hex_16.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SemisimpleOfInjective
import Definitions.hex_68.hex_ff.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverStd
import Definitions.hex_e6.hex_13.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ResidualConstruction
import Definitions.hex_b3.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CharacterValuesInjectiveLength
import Definitions.hex_09.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PointObjectsTransportAlongConjugationOverFractioStatement
import Definitions.hex_81.hex_09.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PointGaloisRepsConjugateOverFractionFieldStatement
import Definitions.hex_62.hex_18.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ComplementOfCharactersUniqueUpToConjStatement
import Definitions.hex_ae.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsGlobalObjectsEveryFamilyWild
import Theorems.hex_b3.hex_fc.Thm_GlobalTheory_CharCancel_overK_apply
import Theorems.hex_ac.hex_b2.Thm_GlobalTheory_ConsExists_consExist
import Theorems.hex_62.hex_03.Thm_GlobalTheory_ConsExists_overK_apply
import Theorems.hex_e9.hex_85.Thm_GlobalTheory_SpanIdem_overK_apply
import Theorems.hex_98.hex_c7.Thm_GlobalTheory_T_complement_of_characters_unique_up_to_conj
import Theorems.hex_9c.hex_00.Thm_GlobalTheory_T_pointGaloisReps_conjugate_over_fraction_field
import Theorems.hex_a8.hex_6a.Thm_GlobalTheory_T_pointObjects_transport_along_conjugation_over_fraction_field


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 NumberField IsDedekindDomain Polynomial GlobalTheory.EtaJoin GlobalTheory.CoefDuty
open GlobalTheory GlobalTheory.ConsEveryFamilyWild
namespace GlobalTheory.ConsEveryFamilyWild
theorem _root_.solution : GlobalTheory.TwSys.Cheb → ∀ {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (N : NData R H what₂) (i : N.Loc) (r₀ : N.X i → (GE N →* GL (Fin R.nV) (N.O i))) (ρ₀ : N.X i → (GE N →* GL (Fin R.r) (N.O i))), GoodR N i r₀ → TakenWild N i r₀ ρ₀ → ∀ (r : N.X i → (GE N →* GL (Fin R.nV) (N.O i))) (ρ : N.X i → (GE N →* GL (Fin R.r) (N.O i))), GoodR N i r → ∀ π ∈ N.Z i, (∃ e, GlobalTheory.IndefiniteRowSideFullHecke.CongruenceModuleMatrices.IsDecomp (t := R.t) (r π) (ρ π) (N.chi i) e) → ∃ S : IdempotentChoiceData N i, GoodCongruenceObjects N r ρ π S ∧ IsWildInertiaCyclotomicElement N i S.g0 := by
  intro hC R H what₂ N i r₀ ρ₀ h₀ hT r ρ hr π hπ hd
  obtain ⟨A, a1, a2, a3, a4, a5, a6, a7, TA, repA, ρA, χA, hE, hS, hCh⟩ := hT
  obtain ⟨g0, L, eB, e1, X0, hg, hch, hroots⟩ := hCh π hπ
  obtain ⟨S₀, hg0, -, -, -, hS₀⟩ := (GlobalTheory.ConsExists.consExist N i r₀ ρ₀ A TA repA ρA χA
    (fun x => (h₀ x).1) hE hS).2.2 π hπ g0 L eB e1 X0 hg.1 hch hroots
  have hconj := GlobalTheory.T.pointGaloisReps_conjugate_over_fraction_field hC N i r₀ r h₀ hr
  have hd₀ : ∃ e, GlobalTheory.IndefiniteRowSideFullHecke.CongruenceModuleMatrices.IsDecomp (t := R.t) (r₀ π) (ρ₀ π) (N.chi i) e := by
    refine ⟨S₀.e, fun g u => ?_⟩
    rw [GlobalTheory.ConsExists.overK_apply, GlobalTheory.ConsExists.overK_apply]
    exact hS₀.2.1 g u
  have hρ := GlobalTheory.T.complement_of_characters_unique_up_to_conj N i r₀ r ρ₀ ρ π (h₀ π).2.1 (hconj π) hd₀ hd
  obtain ⟨S, hSg, hS⟩ := GlobalTheory.T.pointObjects_transport_along_conjugation_over_fraction_field N i r₀ r ρ₀ ρ π hconj hρ S₀ hS₀
  exact ⟨S, hS, by rw [hSg, hg0]; exact hg⟩
end GlobalTheory.ConsEveryFamilyWild
