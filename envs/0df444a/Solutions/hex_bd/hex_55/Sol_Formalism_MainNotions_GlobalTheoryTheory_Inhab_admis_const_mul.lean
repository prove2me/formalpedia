-- Prove2me | solution 1 for Formalism.MainNotions.GlobalTheoryTheory.Inhab.admis_const_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T09:53:59.202169+00:00
-- url     : https://prove2.me/submissions/31bdbdb2-74e6-4ad5-845b-82615f19cf40

import Mathlib
import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_df.hex_1f.Def_Formalism_SharpRestriction_GlobalSchurBounds_TaylorLogMetric
import Definitions.hex_aa.hex_ba.Def_Formalism_SharpRestriction_GlobalSchurBounds_FormalGroupJets
import Definitions.hex_10.hex_e6.Def_Formalism_SharpRestriction_GlobalSchurBounds_FlipTwoThree
import Definitions.hex_15.hex_c4.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLattice
import Definitions.hex_66.hex_8b.Def_Formalism_SharpRestriction_GlobalSchurBounds_CMFieldLemmas
import Definitions.hex_b0.hex_98.Def_Formalism_SharpRestriction_GlobalSchurBounds_ShortIntervalPrimes
import Definitions.hex_8a.hex_2d.Def_Formalism_SharpRestriction_GlobalSchurBounds_LocalCountingBounds
import Definitions.hex_13.hex_d5.Def_Formalism_SharpRestriction_GlobalSchurBounds_ZetaZeroFreeRegion
import Definitions.hex_0a.hex_2f.Def_Formalism_SharpRestriction_GlobalSchurBounds_GL3Theta
import Definitions.hex_0f.hex_1e.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLatticesGL3
import Definitions.hex_bc.hex_68.Def_Formalism_SharpRestriction_GlobalSchurBounds_KernelEntryData
import Definitions.hex_bb.hex_56.Def_Formalism_SharpRestriction_GlobalSchurBounds_QuadraticLogDerivCongr
import Definitions.hex_aa.hex_72.Def_Formalism_SharpRestriction_GlobalSchurBounds_Joints
import Definitions.hex_1b.hex_5a.Def_Formalism_LocalRingCardinality_SpanPowerMembership
import Definitions.hex_ba.hex_52.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardIntegralLatticeExists
import Theorems.hex_5b.hex_8e.Thm_Formalism_MainNotions_GlobalTheoryTheory_Inhab_dens_const_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory Formalism.MainNotions.GlobalTheoryTheory.Inhab
open Formalism.BasicNotions Formalism.MainNotions.flipTwoThree NumberField
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.MainNotions.GlobalTheoryTheory.Inhab
theorem _root_.solution {D : D7} {i : ℕ} {s : D.what₂.LL →+* ℂ} (T : Torus D i s) (c : ℂ)
    {Th : (Gx D i → ℂ) → ℂ} (h : T.Admis Th) : T.Admis (fun z => c * Th z) := by
  refine ⟨h.1.const_mul c, fun y hy z => ?_, ?_⟩
  · rw [dens_const_mul, dens_const_mul, h.2.1 y hy z]
  · have : dens D i s (fun z => c * Th z) = fun z => ‖c‖ ^ 2 * dens D i s Th z :=
      funext (dens_const_mul D i s c Th)
    rw [this]
    exact h.2.2.const_mul _
end Formalism.MainNotions.GlobalTheoryTheory.Inhab
