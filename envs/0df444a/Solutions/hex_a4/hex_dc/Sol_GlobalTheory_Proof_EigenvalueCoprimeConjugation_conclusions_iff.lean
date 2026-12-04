-- Prove2me | solution 1 for GlobalTheory.Proof.EigenvalueCoprimeConjugation.conclusions_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T12:41:17.143708+00:00
-- url     : https://prove2.me/submissions/744f63a0-1060-4abe-adc3-0a484609ac35

import Mathlib
import Definitions.hex_6a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsobaricDiscreteSelfDualStrongMultiplicityOne
import Definitions.hex_2c.hex_e1.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_TameEigenvaluesTypePrimes
import Definitions.hex_ee.hex_74.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TeichmullerInertiaLabelCondition
import Definitions.hex_6e.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EigenvalueCoprimeConjugation
import Theorems.hex_73.hex_5d.Thm_GlobalTheory_Proof_EigenvalueCoprimeConjugation_eigenvalues_iff
import Theorems.hex_9c.hex_ef.Thm_GlobalTheory_Proof_EigenvalueCoprimeConjugation_exists_frobConj_of_eigenvalues

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.EigenvalueCoprimeConjugation
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual Formalism.CyclotomicNorms ReciprocityTheory.Gal Polynomial NumberField IsDedekindDomain
open GlobalTheory.TameLabels GlobalTheory.WeilDeligne GlobalTheory.IndefiniteRowSideFullHecke.TameEigenvaluesTypePrimes
variable (D : D7)
namespace GlobalTheory.Proof.EigenvalueCoprimeConjugation
theorem _root_.solution {σ : D.what₂.FT} {i : D.nd.Loc} {k : Fin 2} (v : D.nd.PlG k)
    (hg : D.nd.goodRow σ) (hl : D.nd.l i ≠ D.host.g k) :
    (EigenClause D σ i k v ∧ ∃ φ : G D.host.E D.nd.Om, FrobConj D σ i k v φ) ↔
      (TameEigenvalues D σ i k v ∧
        ∃ φ : G D.host.E D.nd.Om, IsFrobAtType D k v φ ∧ FrobConj D σ i k v φ) :=
  ⟨fun h => ⟨(eigenvalues_iff D σ i k v).1 h.1, exists_frobConj_of_eigenvalues D hg hl h.1⟩,
    fun ⟨h, φ, _, hφ⟩ => ⟨(eigenvalues_iff D σ i k v).2 h, φ, hφ⟩⟩
end GlobalTheory.Proof.EigenvalueCoprimeConjugation
