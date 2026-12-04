-- Prove2me | solution 1 for GlobalTheory.CoverHalf.coverHalf_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T20:17:58.530136+00:00
-- url     : https://prove2.me/submissions/032fb4da-e0a9-47fd-85e1-68af4f00621b

import Mathlib
import Definitions.hex_5b.hex_c9.Def_Formalism_LocalToGlobal_IndefiniteReal_OneMapT
import Definitions.hex_d3.hex_51.Def_Formalism_LocalToGlobal_ProjectiveLattices_LevelPb
import Definitions.hex_15.hex_2e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GSplit
import Definitions.hex_be.hex_68.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsHalfOfBasePins

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain UniqueFactorizationMonoid
open Formalism.BasicNotions Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.FWT Formalism.L2.Pj Formalism.L2.Pj.LPb ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped Pointwise
open GlobalTheory GlobalTheory.CoverHalf
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace GlobalTheory.CoverHalf
theorem _root_.solution {Q : Finset (Pl D.host.E)} {PP : Pl D.host.E} (h : PP ∈ Q) : coverHalf D Q ≤ PP.asIdeal := by
  classical
  unfold coverHalf
  refine (Ideal.prod_le_inf.trans (Finset.inf_le (b := PP.under (𝓞 D.host.K)) ?_)).trans Ideal.map_comap_le
  convert Finset.mem_image_of_mem _ h
end GlobalTheory.CoverHalf
