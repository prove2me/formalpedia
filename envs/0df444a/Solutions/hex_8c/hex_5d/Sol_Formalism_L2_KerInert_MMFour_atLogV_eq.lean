-- Prove2me | solution 1 for Formalism.L2.KerInert.MMFour.atLogV_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T06:38:02.710216+00:00
-- url     : https://prove2.me/submissions/2af86ac5-34a5-403b-abd9-a6973f64b103

import Definitions.hex_a3.hex_41.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsMM
import Definitions.hex_9b.hex_cb.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntTens
import Definitions.hex_89.hex_b8.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_MMFour

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.MMFour
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.RestC Formalism.L2.KerInert.IntTens
variable {D : D7} {N N' n n' m m' : ℕ} (eR : Fin N' ≃ Fin n' × Fin m') (eC : Fin N ≃ Fin n × Fin m)
variable {p : ℕ} [Fact p.Prime] (lam : Qbar →+* ℂ_[p]) (Λ : AddSubgroup ℂ)
  (C : WeierstrassCurve.VariableChange ℂ_[p]) (wq : PowerSeries ℂ_[p])
namespace Formalism.L2.KerInert.MMFour
theorem _root_.solution {r NN NN' : ℕ} (v : Fin r → (D.what₂.Tau × Fin NN' × Fin NN → ℂ_[p]))
    (F : MvPowerSeries (D.what₂.Tau × Fin NN' × Fin NN) ℂ_[p]) :
    atLogV D lam Λ C wq v F = MvPowerSeries.substAlgHom (atLogVA_hasSubst lam Λ C wq v) F := by
  rw [MvPowerSeries.coe_substAlgHom]; rfl
end Formalism.L2.KerInert.MMFour
