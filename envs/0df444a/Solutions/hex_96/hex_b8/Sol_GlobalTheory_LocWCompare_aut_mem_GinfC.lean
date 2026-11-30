-- Prove2me | solution 1 for GlobalTheory.LocWCompare.aut_mem_GinfC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T02:28:32.211125+00:00
-- url     : https://prove2.me/submissions/38b2d876-3409-4145-b855-897e2766efee

import Mathlib
import Definitions.hex_f2.hex_4f.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedLocW
import Definitions.hex_55.hex_f2.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_SymplecticTensorMeasures
import Definitions.hex_df.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IntegralTransport
import Theorems.hex_10.hex_69.Thm_GlobalTheory_LocWCompare_finPart_cA
import Theorems.hex_33.hex_d4.Thm_GlobalTheory_IndefiniteRowSideFullHecke_SymplecticTensorMeasures_basConj_fix
import Theorems.hex_d4.hex_9e.Thm_GlobalTheory_IndefiniteRowSideFullHecke_SymplecticTensorMeasures_cA_cA


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta MeasureTheory NumberField Matrix
open GlobalTheory.IndefiniteRowSideFullHecke.SymplecticTensorMeasures (cE cE_cE cA_inc cA_cA ConjIsom basConj basConj_fix omTens pairAut realFac htStd IsFinK)
open scoped TensorProduct
open GlobalTheory GlobalTheory.LocWCompare
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {V : HSp D}
namespace GlobalTheory.LocWCompare
theorem _root_.solution (s : ConjIsom V) {k : GA D V} (hk : k ∈ GinfC V) : s.aut k ∈ GinfC V := by
  have hk' : Formalism.UG.bc (finPart D) (matHom V k) = 1 := hk
  have h2 : Formalism.UG.bc (finPart D) (cG D _ (matHom V k)) = 1 := by
    apply Units.ext
    have h3 : (mt V k).map (finPart D) = 1 := congrArg Units.val hk'
    have h4 : ((mt V k).map (cA D)).map (finPart D) =
        ((mt V k).map (finPart D)).map (sigR (Af D.host.F) D.sp.cm.sig) := by
      funext i j; exact finPart_cA _
    change ((mt V k).map (cA D)).map (finPart D) = 1
    rw [h4, h3, Matrix.map_one _ (map_zero _) (map_one _)]
  change Formalism.UG.bc (finPart D) (matHom V (s.aut k)) = 1
  rw [matHom_aut, map_mul, map_mul, h2, map_inv, mul_one, mul_inv_cancel]
end GlobalTheory.LocWCompare
