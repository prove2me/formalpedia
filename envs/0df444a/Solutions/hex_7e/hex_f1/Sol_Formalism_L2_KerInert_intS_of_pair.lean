-- Prove2me | solution 1 for Formalism.L2.KerInert.intS_of_pair
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T06:55:19.916087+00:00
-- url     : https://prove2.me/submissions/a0ee8a3f-af15-4d31-9202-1e3a3ceb2617

import Definitions.hex_a7.hex_e3.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsInt
import Definitions.hex_ac.hex_e3.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_FinalEq
import Definitions.hex_3e.hex_4b.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntAsm
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker
namespace Formalism.L2.KerInert
theorem _root_.solution (hPair : PairFact) {D : D7} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ} {p : ℕ} [Fact p.Prime]
    {lam : Qbar →+* ℂ_[p]} {N N' : ℕ}
    {L L₁ : Submodule (𝓞 D.host.E) (Fin N → D.host.E)} {L' L₁' : Submodule (𝓞 D.host.E) (Fin N' → D.host.E)}
    (hE : EqAt D p L L₁) (hE' : EqAt D p L' L₁') {F : MvPowerSeries (D.what₂.Tau × Fin N' × Fin N) ℂ_[p]}
    (h : IntS D (tor0 D cc δ) p lam L₁ L₁' F) : IntS D (tor0 D cc δ) p lam L L' F := by
  intro C wq r b hC hwq hb hon
  exact h C wq r b hC hwq ((hPair D cc δ p N N' L L₁ L' L₁' hE hE').1 r b hb) hon
end Formalism.L2.KerInert
