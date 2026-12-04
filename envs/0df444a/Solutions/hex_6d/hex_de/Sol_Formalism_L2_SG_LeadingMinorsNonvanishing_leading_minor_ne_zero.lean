-- Prove2me | solution 1 for Formalism.L2.SG.LeadingMinorsNonvanishing.leading_minor_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T20:24:47.792486+00:00
-- url     : https://prove2.me/submissions/a8bb76de-4624-49a3-965a-b17a108184c9

import Definitions.hex_5b.hex_a0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_TermTieOf
import Definitions.hex_34.hex_a9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CellFin
import Definitions.hex_ec.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals
import Definitions.hex_37.hex_8c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LeadingMinors
import Theorems.hex_e5.hex_1f.Thm_Formalism_MainNotions_LatticeGluingRadicals_b_G_pos
import Theorems.hex_53.hex_33.Thm_Formalism_MainNotions_LatticeGluingRadicals_b_tauG
import Theorems.hex_9b.hex_c7.Thm_Formalism_MainNotions_LatticeGluingRadicals_p_posX
import Theorems.hex_2a.hex_4d.Thm_Formalism_MainNotions_LatticeGluingRadicals_p_starConj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.BridgeLemma Formalism.MainNotions.LatticeGluingRadicals
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LeadingMinorsNonvanishing
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.SG.LeadingMinorsNonvanishing
theorem _root_.solution {D : D7} {T T' : ℕ} (hT : 0 < T) (F : LFlag (hS D) D.R.rS (T : D.host.E))
    (F' : LFlag (hS D) D.R.rS (T' : D.host.E)) (hz : F.zt = F.fl.z) (hz' : F'.zt = F'.fl.z) (hG : Gval F F' ≠ 0) :
    Dr1 F F' ≠ 0 := by
  intro h0
  obtain ⟨τ⟩ : Nonempty (D.host.E →+* ℂ) := inferInstance
  have h1 := (b_G_pos (p_starConj D) hT F F' hz hz' hG (p_posX D T hT F) τ).1
  rw [b_tauG (p_starConj D) F F' τ, h0, map_zero, norm_zero, Complex.ofReal_re] at h1
  have h2 : (0:ℝ) ≤ (T:ℝ) * T' * ‖τ (Dr F F')‖ ^ 2 := by positivity
  nlinarith
end Formalism.L2.SG.LeadingMinorsNonvanishing
