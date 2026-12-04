-- Prove2me | solution 1 for Formalism.L2.SG.Pf.AllRowsKCRT.mkG_Kg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T01:01:56.694103+00:00
-- url     : https://prove2.me/submissions/a83e366f-d525-4ffc-a95b-c13349a167cf

import Mathlib
import Definitions.hex_bc.hex_9e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_AllRowsOf
import Definitions.hex_61.hex_44.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LatDictZGlueA
import Definitions.hex_54.hex_99.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsKCRT
import Theorems.hex_f5.hex_d5.Thm_Formalism_L2_SG_Pf_AllRowsKCRT_pm_sub_one
import Theorems.hex_b4.hex_cf.Thm_Formalism_L2_SG_Pf_AllRowsKCRT_fmat_mkG
import Theorems.hex_68.hex_95.Thm_Formalism_L2_SG_Pf_AllRowsKCRT_smul_Lf
import Theorems.hex_22.hex_ef.Thm_Formalism_L2_SG_Pf_AllRowsKCRT_mkG_K
import Theorems.hex_90.hex_ce.Thm_Formalism_L2_SG_Pf_BunEx_Unip_smul_Lf
import Theorems.hex_5b.hex_d2.Thm_Formalism_L2_SG_Pf_unitaryCongruence_K_sub_mv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.AllRowsKCRT
open NumberField Matrix IsDedekindDomain Formalism.MainNotions.S Formalism.L2.SG.Pf.unitaryCongruence
open scoped TensorProduct
variable (I : AutInst)
open LatDictZ.Z5
namespace Formalism.L2.SG.Pf.AllRowsKCRT
theorem _root_.solution {u : I.E ⊗[I.F] Af I.F} (hu : u * u = u) (hσ : Formalism.UG.sigR I.cm.sig (Af I.F) u = u)
    (hI : u ∈ IntAf I.F I.E) {m : ℕ} {c : I.E ⊗[I.F] Af I.F} (hc : c ∈ IntAf I.F I.E)
    (huc : u = (m : I.E ⊗[I.F] Af I.F) * c) {x : I.Gf} (hx : x ∈ I.Kset) : mkG I u hu hσ x ∈ I.Kg m := by
  refine ⟨mkG_K I hu hσ hI hx, fun y hy => ⟨c • ((I.fmat x - 1) *ᵥ y), smul_Lf I hc (K_sub_mv I hx hy), ?_⟩⟩
  rw [fmat_mkG, pm_sub_one, Matrix.smul_mulVec, huc, mul_smul]
end Formalism.L2.SG.Pf.AllRowsKCRT
