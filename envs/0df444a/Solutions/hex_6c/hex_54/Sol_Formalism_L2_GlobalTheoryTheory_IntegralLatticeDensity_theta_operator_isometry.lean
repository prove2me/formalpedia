-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.theta_operator_isometry
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T10:50:20.250597+00:00
-- url     : https://prove2.me/submissions/7f17c290-40b1-4bad-98cc-c11e4862a366

import Mathlib
import Definitions.hex_b8.hex_ae.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PHfInt
import Definitions.hex_8b.hex_a2.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PSelfDual
import Definitions.hex_23.hex_a4.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PThIndep
import Theorems.hex_79.hex_7b.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_hermitian_form_integral_values
import Theorems.hex_88.hex_ef.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_IopIso_of_parts
import Theorems.hex_68.hex_bf.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_self_dual_lattice


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric
namespace Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity
theorem _root_.solution : ∀ D : D7, ∀ cc : Ideal (𝓞 D.host.K), IsCurveIdeal D cc → ∀ δ : ℂ,
    IsDiscriminantTwelfthRootOfIdealLattice D cc δ → IopIso D (tor0 D cc δ) :=
  IopIso_of_parts hermitian_form_integral_values self_dual_lattice
end Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity
