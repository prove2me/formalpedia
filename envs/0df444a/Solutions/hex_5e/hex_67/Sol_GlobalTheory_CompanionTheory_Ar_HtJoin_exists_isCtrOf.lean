-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.HtJoin.exists_isCtrOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T12:51:02.424873+00:00
-- url     : https://prove2.me/submissions/384d4246-18a8-44af-a431-9bb80b09c575

import Mathlib
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_9a.hex_72.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapStalkMap
import Definitions.hex_d8.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ProjectiveModelNonempty
import Definitions.hex_7f.hex_6b.Def_Development_WeilBound_CoreStatements_VolumeEquality_RegularFunctionChartAdjoin
import Definitions.hex_36.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsUniqueDominatingMapStatement
import Definitions.hex_01.hex_af.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsNormalisationStatement
import Definitions.hex_91.hex_22.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FiniteExtensionCoordsCompare
import Theorems.hex_8d.hex_d8.Thm_GlobalTheory_CompanionTheory_Ar_RegAtDom_regAt_dominates


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HtJoin
variable {X Y : Scheme.{0}} {Ω Ω' : Type} [Field Ω] [Field Ω']
namespace GlobalTheory.CompanionTheory.Ar.HtJoin
theorem _root_.solution {ξ : Spec (CommRingCat.of Ω) ⟶ X} {ξ' : Spec (CommRingCat.of Ω') ⟶ Y} {f : Y ⟶ X} {i : Ω →+* Ω'}
    (hf : Dominates ξ' ξ f i) (hg : IsCptGen ξ') (q : Cpt ξ') : ∃ h : genPt ξ ⤳ f q.1, IsCtrOf i ⟨f q.1, h⟩ q := by
  obtain ⟨h, h1, h2⟩ := RegAtDom.regAt_dominates X Ω ξ Y Ω' ξ' f i hf q
  exact ⟨h, h1, h2 hg⟩
end GlobalTheory.CompanionTheory.Ar.HtJoin
