-- Prove2me | solution 1 for Formalism.L2.SG.Pf.KppRedW.Wq_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T06:36:37.183681+00:00
-- url     : https://prove2.me/submissions/411c8672-b8b0-4ce6-8a85-ba92c214d926

import Mathlib
import Definitions.hex_af.hex_57.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsRedKerA
import Definitions.hex_72.hex_25.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_KppRedW
import Theorems.hex_c5.hex_db.Thm_Formalism_L2_SG_Pf_RedBasicsPf_smul_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.KppRedW
open Formalism.MainNotions.S Formalism.L2.SG.Pf.RowDictPf PIW.AdelClassFin Formalism.L2.SG.Pf.RedBasicsPf Formalism.L2.SG.Pf.unitaryCongruence
  Formalism.L2.SG.Pf.AllRowsRedKerA
variable (I : AutInst)
variable (w : HeightOneSpectrum (𝓞 I.E))
variable {I w}
namespace Formalism.L2.SG.Pf.KppRedW
theorem _root_.solution {t : I.E ⊗[I.F] Af I.F} (ht : t ∈ Wq I w) {y : Fin I.n → I.E ⊗[I.F] Af I.F} (hy : y ∈ I.Lf) :
    t • y ∈ Lq I w := by
  induction ht using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, ha, rfl⟩ := hx
    exact smul_mem I w ha hy
  | zero => rw [zero_smul]; exact zero_mem _
  | add x z _ _ hx hz => rw [add_smul]; exact add_mem hx hz
  | smul r x _ hx =>
    have e : (r • x) • y = r • (x • y) := by
      show ((r : I.E ⊗[I.F] Af I.F) * x) • y = (r : I.E ⊗[I.F] Af I.F) • (x • y)
      rw [mul_smul]
    rw [e]
    exact (Lq I w).smul_mem r hx
end Formalism.L2.SG.Pf.KppRedW
