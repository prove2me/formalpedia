-- Prove2me | solution 1 for Formalism.L2.SG.Pf.WFL.hJ_crdA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T15:04:49.671175+00:00
-- url     : https://prove2.me/submissions/16cf3fb1-d4cc-4e3d-9b3d-ad529b5f0c8e

import Mathlib
import Definitions.hex_42.hex_24.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_BesselLevi
import Definitions.hex_72.hex_61.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_SCompact
import Definitions.hex_3c.hex_6c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_QuotRaw
import Theorems.hex_4a.hex_b4.Thm_Formalism_L2_SG_Pf_WFL_hform_crdA
import Theorems.hex_f3.hex_9d.Thm_Formalism_L2_SG_Pf_hJ_rv_sc
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory NumberField Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.CayleySignature
open Formalism.L2.SG.SplitPrimeNormLemmas
open scoped InnerProductSpace
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.WFL
variable {k r : ℕ}
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace Formalism.L2.SG.Pf.WFL
theorem _root_.solution (A : UnitaryGroupInstance D) (v : InfinitePlace A.I.F) (p q : (VS D).V) :
    hJ (A.I.ε v) (rv A.I v (crdOf A.I A.ιE A.bas p)) (rv A.I v (crdOf A.I A.ιE A.bas q)) =
      A.I.φ v (A.ιE.symm ((VS D).hT p q)) := by
  rw [Formalism.L2.SG.Pf.hJ_rv_sc, ← hform_crdA A p q, RingEquiv.symm_apply_apply]
end Formalism.L2.SG.Pf.WFL
