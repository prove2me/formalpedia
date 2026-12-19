-- Prove2me | solution 1 for UpperTheory.V.Z.Tf.GlobalTraceComparison.Asm.muConj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-19T01:11:14.126906+00:00
-- url     : https://prove2.me/submissions/57dc96e5-47ec-4ebb-945b-73bd5abb4f5e

import Definitions.hex_7a.hex_49.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GlobalTraceComparison_TraceAsymptotics_SplitLineAlt
import Definitions.hex_a8.hex_4d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsUnitAtOfValuation
import Definitions.hex_a4.hex_15.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GlobalTraceComparison_TraceAsymptotics_MuConj
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_fe.hex_6d.Thm_Formalism_L2_Host_HChar_val_eq
import Theorems.hex_a7.hex_97.Thm_Formalism_L2_Host_unif_spec
import Theorems.hex_8d.hex_5c.Thm_GlobalTheory_CompanionTheory_MuLocal_isUnifAt_conj
import Theorems.hex_35.hex_0e.Thm_GlobalTheory_CompanionTheory_MuLocal_loc_mul_loc_conj
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_c7.hex_48.Thm_GlobalTheory_LFun_IsEta_val_eq
import Theorems.hex_c5.hex_06.Thm_GlobalTheory_Mem_Chr_HChar_val_eq
import Theorems.hex_a2.hex_8c.Thm_GlobalTheory_Mem_Chr_unif_spec
import Theorems.hex_47.hex_a9.Thm_GlobalTheory_RowPar_LocWIndep_at


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.L2.Host
namespace UpperTheory.V.Z.Tf.GlobalTraceComparison.Asm
theorem _root_.solution :
    UpperTheory.V.Z.Tf.GlobalTraceComparison.Asm.MuConj := by
  intro E _ _ _ μ e hμ w _ hun
  have hc := GlobalTheory.CompanionTheory.MuLocal.loc_mul_loc_conj hμ w
    (Formalism.L2.Host.atFin (GlobalTheory.ThetaSatake.cw w) (Formalism.L2.Host.unif (GlobalTheory.ThetaSatake.cw w)))
  rw [μ.val_eq hun _ (GlobalTheory.CompanionTheory.MuLocal.isUnifAt_conj w _ (Formalism.L2.Host.unif_spec _))] at hc
  exact eq_inv_of_mul_eq_one_left hc
end UpperTheory.V.Z.Tf.GlobalTraceComparison.Asm
