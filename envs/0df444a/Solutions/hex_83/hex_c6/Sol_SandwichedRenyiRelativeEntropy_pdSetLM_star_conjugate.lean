-- Prove2me | solution 1 for SandwichedRenyiRelativeEntropy.pdSetLM_star_conjugate
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:58:50.863371+00:00
-- url     : https://prove2.me/submissions/84a55a53-cb3b-4a45-8695-97f3950bb361

import Definitions.hex_d9.hex_ad.Def_Quantum_QuantumEntropy_Common_PositiveDefiniteCertificates
import Definitions.hex_73.hex_08.Def_Quantum_QuantumEntropy_Common_OperatorScalarTower
import Definitions.hex_a6.hex_5f.Def_Quantum_QuantumEntropy_Common_TracePositiveDefinite
import Theorems.hex_32.hex_22.Thm_SandwichedRenyiRelativeEntropy_pdSetLM_strictPositivity_certificate


set_option autoImplicit true
open QuantumState
open scoped ComplexOrder NNReal Topology
open SandwichedRenyiRelativeEntropy
open LiebAndoTrace GeneralizedPerspectiveFunction
universe u''
variable {ℋ : Type u''} [Qudit ℋ] [Nontrivial ℋ]
omit [Nontrivial ℋ]
namespace SandwichedRenyiRelativeEntropy
theorem _root_.solution {A B : L ℋ} (hA : A ∈ pdSetLM (ℋ := ℋ)) (hB : IsUnit B) :
    star B * A * B ∈ pdSetLM (ℋ := ℋ) := by
  apply (pdSetLM_strictPositivity_certificate _).2
  exact hB.isStrictlyPositive_star_left_conjugate_iff.mpr
    ((pdSetLM_strictPositivity_certificate A).1 hA)
end SandwichedRenyiRelativeEntropy
