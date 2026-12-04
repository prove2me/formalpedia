-- Prove2me | solution 1 for Formalism.L2.SG.Pf.AllRowsKpp.card_JJ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T04:33:24.240438+00:00
-- url     : https://prove2.me/submissions/c85a8617-6be7-4139-b7a5-7be5b8f2d2a7

import Mathlib
import Definitions.hex_16.hex_08.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsFin
import Definitions.hex_cc.hex_16.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_DstarIdxPf
import Definitions.hex_a0.hex_1a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsKpp
import Theorems.hex_81.hex_ba.Thm_Formalism_L2_SG_Pf_AllRowsKpp_card_conj
import Theorems.hex_64.hex_96.Thm_Formalism_L2_SG_Pf_AllRowsKpp_prod_sigma_const
import Theorems.hex_66.hex_53.Thm_Formalism_SLP_GlobalBoundRefinements_P_JJ
import Theorems.hex_4f.hex_bd.Thm_MassDataIdxSteps_card_conj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.AllRowsKpp
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.ArithmeticCylinders Formalism.L2.SG.HidaSetting Formalism.L2.SG.AllRowsOf Formalism.L2.SG.Pf.AllRowsRhoX
  Formalism.L2.SG.Pf.AllRowsFin
variable {D : D7}
namespace Formalism.L2.SG.Pf.AllRowsKpp
theorem _root_.solution (P : G0g D.nd) : (JJ P).card = cJ D (D.host.g 0) ^ D.R.f * cJ D (D.host.g 1) ^ D.R.f := by
  classical
  rw [← prod_sigma_const (fun k => cJ D (D.host.g k))]
  unfold JJ
  rw [← Fintype.card_subtype]
  calc Fintype.card {x : G0g D.nd // ∀ kv, JPred D.R.k (D.R.m / 2 - 1) (cjM P x kv)}
      = Fintype.card (∀ kv : (Σ k : Fin 2, D.nd.PlG k), {M : GL (Fin D.R.r) (ZMod (D.host.g kv.1)) //
          JPred D.R.k (D.R.m / 2 - 1) (((P kv)⁻¹ * M * P kv : GL (Fin D.R.r) (ZMod (D.host.g kv.1))) :
            Matrix (Fin D.R.r) (Fin D.R.r) (ZMod (D.host.g kv.1)))}) :=
        Fintype.card_congr (@Equiv.subtypePiEquivPi (Σ k : Fin 2, D.nd.PlG k)
          (fun kv => GL (Fin D.R.r) (ZMod (D.host.g kv.1)))
          (fun kv M => JPred D.R.k (D.R.m / 2 - 1) (((P kv)⁻¹ * M * P kv : GL (Fin D.R.r) (ZMod (D.host.g kv.1))) :
            Matrix (Fin D.R.r) (Fin D.R.r) (ZMod (D.host.g kv.1)))))
    _ = ∏ kv : (Σ k : Fin 2, D.nd.PlG k), cJ D (D.host.g kv.1) := by
      rw [Fintype.card_pi]
      refine Finset.prod_congr rfl fun kv _ => ?_
      rw [← Nat.card_eq_fintype_card]
      exact card_conj kv (P kv)
end Formalism.L2.SG.Pf.AllRowsKpp
