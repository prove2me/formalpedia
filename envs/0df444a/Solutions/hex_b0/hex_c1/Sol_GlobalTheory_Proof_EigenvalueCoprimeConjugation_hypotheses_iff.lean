-- Prove2me | solution 1 for GlobalTheory.Proof.EigenvalueCoprimeConjugation.hypotheses_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T10:29:42.753009+00:00
-- url     : https://prove2.me/submissions/cd844d52-87ca-4d39-b653-e88e05b099b1

import Mathlib
import Definitions.hex_6a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsobaricDiscreteSelfDualStrongMultiplicityOne
import Definitions.hex_2c.hex_e1.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_TameEigenvaluesTypePrimes
import Definitions.hex_ee.hex_74.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TeichmullerInertiaLabelCondition
import Definitions.hex_6e.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EigenvalueCoprimeConjugation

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
theorem _root_.solution (σ : D.what₂.FT) (i : D.nd.Loc) (k : Fin 2) (v : D.nd.PlG k) :
    (D.ntypes.cuspidal σ ∧ TameGen D.nd (D.nd.plOm.1 (D.naut.plGw k v)) (D.ntypes.tg k v) ∧
      D.nd.l i ≠ D.host.g k ∧ D.what₂.isot (D.nd.j i) σ ≠ ⊥ ∧ D.nd.goodRow σ) ↔ Guard D σ i k :=
  ⟨fun ⟨hc, _, hl, ho, hg⟩ => ⟨hg, hc, ho, hl⟩,
    fun ⟨hg, hc, ho, hl⟩ => ⟨hc, (D.ntypes.tg_gen k v).2, hl, ho, hg⟩⟩
end GlobalTheory.Proof.EigenvalueCoprimeConjugation
