-- Prove2me | solution 1 for Formalism.L2.SG.Pf.KppRedW.sg_Wq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T12:09:39.532188+00:00
-- url     : https://prove2.me/submissions/fe47c405-00dd-441f-af9c-25c115e04948

import Mathlib
import Definitions.hex_af.hex_57.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsRedKerA
import Definitions.hex_72.hex_25.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_KppRedW
import Theorems.hex_f5.hex_51.Thm_Formalism_L2_SG_Pf_KppRedW_iE_mem
import Theorems.hex_fc.hex_6c.Thm_Formalism_L2_SG_Pf_KppRedW_Wq_mul
import Theorems.hex_2f.hex_e0.Thm_Formalism_L2_NT_IsTeich_map_zero
import Theorems.hex_28.hex_c1.Thm_Formalism_L2_SG_Pf_AllRowsRedKerA_sig_mem_wc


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
theorem _root_.solution {t : I.E ⊗[I.F] Af I.F} (ht : t ∈ Wq I w) : sg I t ∈ Wq I (wc I w) := by
  induction ht using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, ha, rfl⟩ := hx
    have e : sg I (iE I a) = iE I (sigO I a) := by
      show Formalism.UG.sigR I.cm.sig (Af I.F) (Formalism.UG.inclE (F := I.F) (Af I.F) ((a : 𝓞 I.E) : I.E)) = _
      rw [DictLat.sigR_inclE]; rfl
    rw [e]
    exact iE_mem (sig_mem_wc I ha)
  | zero => rw [map_zero]; exact zero_mem _
  | add x z _ _ hx hz => rw [map_add]; exact add_mem hx hz
  | smul r x _ hx =>
    show sg I ((r : I.E ⊗[I.F] Af I.F) * x) ∈ Wq I (wc I w)
    rw [map_mul]
    exact Wq_mul hx (DictLat.sigR_int I r.2)
end Formalism.L2.SG.Pf.KppRedW
