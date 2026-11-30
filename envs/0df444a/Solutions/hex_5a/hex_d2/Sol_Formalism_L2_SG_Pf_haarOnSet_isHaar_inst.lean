-- Prove2me | solution 1 for Formalism.L2.SG.Pf.haarOnSet_isHaar_inst
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T12:13:54.506867+00:00
-- url     : https://prove2.me/submissions/d22be080-255d-4ab9-93d7-220c6cab1a3f

import Mathlib
import Definitions.hex_51.hex_fa.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_HidaSetting
import Definitions.hex_4c.hex_d1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_PoincareInHH
import Definitions.hex_fb.hex_c0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_HaarOn
import Theorems.hex_2b.hex_9d.Thm_Formalism_L2_SG_Pf_haarOnSet_isHaar

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Measure Topology
open scoped ENNReal
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
variable (I : Formalism.MainNotions.S.AutInst)
namespace Formalism.L2.SG.Pf
theorem _root_.solution (H : Subgroup I.Ginf) (hH : IsClosed (H : Set I.Ginf)) (μ : Measure I.Ginf)
    (h : Formalism.L2.SG.HidaSetting.IsHaarOnSet I (H : Set I.Ginf) μ) :
    (μ.comap ((↑) : H → I.Ginf)).IsHaarMeasure ∧ (∀ K : Set I.Ginf, IsCompact K → μ K < ⊤) ∧
      ∀ U : Set I.Ginf, IsOpen U → (U ∩ (H : Set I.Ginf)).Nonempty → 0 < μ U := by
  exact haarOnSet_isHaar H hH μ h.1 h.2.1 h.2.2.1 h.2.2.2
end Formalism.L2.SG.Pf
