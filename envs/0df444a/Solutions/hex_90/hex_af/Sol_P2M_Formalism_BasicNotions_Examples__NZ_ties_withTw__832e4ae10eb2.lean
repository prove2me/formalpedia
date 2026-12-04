-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__NZ_ties_withTw__832e4ae10eb2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T11:54:24.591985+00:00
-- url     : https://prove2.me/submissions/a378b473-f634-473d-8d37-db9fda21a86e

import Definitions.hex_48.hex_a6.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowX
import Definitions.hex_9c.hex_2d.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NStageTrivialCharacterCoeffEq
import Definitions.hex_98.hex_cc.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowY
import Theorems.hex_1f.hex_6f.Thm_Formalism_BasicNotions_NTw_levelLetterCocycles_of_fact
import Theorems.hex_c5.hex_4c.Thm_Formalism_BasicNotions_twCoverPair_of
import Theorems.hex_b2.hex_5d.Thm_P2M_Formalism_BasicNotions_Examples__CD_cdScaleOf_tie_64b2462b285c


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.NZ
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.Examples₂
namespace Formalism.BasicNotions.Examples₂.NZ
theorem _root_.solution (D : D7) (W : TwGap D) (hcd : D.s.cdScale = CD.cdScaleOf D.cd) (hds : dsigTie D)
    (hbu : Rows.BuDefQ D.what₂) (hgood : ∀ σ, D.nd.goodRow σ)
    (hocc : ∀ π, (∃ σ, D.what₂.ft σ = π) ∨ ∃ σ, D.what₂.ft0 σ = π)
    (hgal : IsGalois ℚ ↥D.LL0 := by exact Formalism.BasicNotions.Examples₂.galTop _ rfl) : Ties (withTw D W) where
  cdScale_tie := fun n ε P Q e h1 h2 A hA => by
    show ((D.s.cdScale n ε : ENNReal) • Formalism.REAL.muG ε) A = D.cd.cd P Q _
    rw [hcd]
    exact CD.cdScaleOf_tie D.cd n ε P Q e h1 h2 A hA
  dsig_tie := hds
  bu_def := hbu
  tw_cover := twCoverPair_of (NTw.levelLetterCocycles_of_fact _ W.cover)
  baseField_isGalois := hgal
  ft_occ := hocc
end Formalism.BasicNotions.Examples₂.NZ
