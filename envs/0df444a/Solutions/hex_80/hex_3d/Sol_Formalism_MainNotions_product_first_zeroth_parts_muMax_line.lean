-- Prove2me | solution 1 for Formalism.MainNotions.product_first_zeroth_parts.muMax_line
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T22:58:01.928291+00:00
-- url     : https://prove2.me/submissions/283b48ce-90b1-4bf0-97f1-a61307f0cedf

import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_7f.hex_c9.Def_Formalism_LogVandermondeBounds_HookGammaAmgmMultinomialBounds
import Definitions.hex_31.hex_02.Def_Formalism_GL3MeanSquares_PrimeOrderRamificationResults
import Definitions.hex_a8.hex_3f.Def_Formalism_BranchSandwichDivisors_BranchIsometryProofs_OrthSum
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_aa.hex_da.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_Pc
import Definitions.hex_e8.hex_ba.Def_Formalism_SharpRestriction_GlobalSchurBounds_FiniteModelOfAdmissibleTransports
import Theorems.hex_a6.hex_78.Thm_Formalism_BranchingDeterminantCap_OrthogonalSumAlt_muMax_mono
import Theorems.hex_cb.hex_8b.Thm_Formalism_F_muMax_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.product_first_zeroth_parts
open Formalism.BasicNotions Classical NumberField
open Formalism.LogVandermondeBounds.product_first_zeroth_parts (pair opU opD nmV nmP trV trP opGs opGsStar opFF diaP diaV)
variable (D : D7) (u : D.what₂.Word)
attribute [instance] Unf.LcFin
variable {D u}
variable (D u)
variable {D u}
variable (D u)
variable {D u}
variable (D u)
variable {D u}
variable (D u)
attribute [instance] FreeT.XFin FreeT.act
variable {D u}
namespace Formalism.MainNotions.product_first_zeroth_parts
theorem _root_.solution (h0 : (D.fm u).ramL ≠ ⊥) : (D.fm u).ramLat.muMax ≤ ((D.fm u).lat 0).muMax := by
  have hg := (D.fm u).lat_good 0
  have hle : (D.fm u).ramL ≤ ((D.fm u).lat 0).L := inf_le_left
  have : IsNoetherian (𝓞 D.what₂.LL) ((D.fm u).lat 0).L := isNoetherian_of_fg_of_noetherian _ hg.2.1
  have hfg : (D.fm u).ramL.FG := isNoetherian_submodule.mp this _ hle
  have := Formalism.BranchingDeterminantCap.OrthogonalSumAlt.muMax_mono ((D.fm u).lat 0).b ((D.fm u).lat 0).X hg.1 hfg hg.2.1 hle h0
  show Formalism.HN.muMaxDef _ _ _ ≤ Formalism.HN.muMaxDef _ _ _
  unfold Formalism.HN.muMaxDef
  show 2 * Formalism.HN.muMax (Formalism.HermitianLatticesTheory.realize ((D.fm u).lat 0).b ((D.fm u).lat 0).X) (D.fm u).ramL - _ + _ ≤ _
  linarith
end Formalism.MainNotions.product_first_zeroth_parts
