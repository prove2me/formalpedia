-- Prove2me | solution 1 for GlobalTheory.LocM.ExtA.zz_of_isHTBlowup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T02:52:20.072162+00:00
-- url     : https://prove2.me/submissions/3089707f-cb11-4b1f-b6b3-3d72ac877bec

import Mathlib
import Definitions.hex_f4.hex_94.Def_Formalism_SharpRestriction_Divisibility_ModuliIntegralCharts
import Definitions.hex_09.hex_6e.Def_Formalism_SharpRestriction_Divisibility_BoundaryLocalData
import Definitions.hex_1c.hex_35.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExtensionPropertyPi
import Theorems.hex_5b.hex_af.Thm_GlobalTheory_LocM_ExtA_aHTI_pi

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LocM
open Formalism.BasicNotions Formalism.MainNotions NumberField
variable {D : D7} {r j p : ℕ} {ι : Type}
variable [Finite ι] [Nonempty ι] {L : ι → ModuliIntegralCharts.Loc D r j p} (G : ∀ v, ModuliIntegralCharts.ExtA D (L v))
namespace GlobalTheory.LocM
namespace ExtA
theorem _root_.solution (HI : ∀ v, (G v).aHTI) {n : ℕ} (hn : 3 ≤ n) {Z' : (Loc.pi L).Mdl}
    (hZ : (Loc.pi L).IsHTBlowup Z' ((Loc.pi L).Xn n)) : (ExtA.pi G).ZZ n Z' := by
  obtain ⟨h, hh, rfl⟩ := ((ExtA.pi G).IsHTBlowup_def n Z' hn).1 hZ
  obtain ⟨h₁, h₂⟩ := ExtA.aHTI_pi G HI n hn h hh
  exact .blow _ (.base (some n) ⟨hn, le_rfl⟩) h₁ h₂
end ExtA
end GlobalTheory.LocM
