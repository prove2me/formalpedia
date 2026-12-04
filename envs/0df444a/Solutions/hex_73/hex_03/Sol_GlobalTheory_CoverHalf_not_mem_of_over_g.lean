-- Prove2me | solution 1 for GlobalTheory.CoverHalf.not_mem_of_over_g
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T20:35:48.135952+00:00
-- url     : https://prove2.me/submissions/3869c3ba-9894-450f-ad87-56edbe206621

import Mathlib
import Definitions.hex_5b.hex_c9.Def_Formalism_LocalToGlobal_IndefiniteReal_OneMapT
import Definitions.hex_d3.hex_51.Def_Formalism_LocalToGlobal_ProjectiveLattices_LevelPb
import Definitions.hex_15.hex_2e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GSplit
import Definitions.hex_be.hex_68.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsHalfOfBasePins
import Theorems.hex_88.hex_cd.Thm_GlobalTheory_CoverHalf_not_mem_of_coprime
import Theorems.hex_89.hex_09.Thm_GlobalTheory_CoverHalf_g_coprime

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
theorem _root_.solution (PP : Pl D.host.E) (h : ((D.host.g 0 * D.host.g 1 : ℕ) : 𝓞 D.host.E) ∈ PP.asIdeal) :
    ((D.host.QS * D.host.q * Ideal.absNorm D.host.ccK : ℕ) : 𝓞 D.host.E) ∉ PP.asIdeal :=
  not_mem_of_coprime PP.isPrime.ne_top (Nat.Coprime.mul_left (g_coprime D 0) (g_coprime D 1)) h
end GlobalTheory.CoverHalf
