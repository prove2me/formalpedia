-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Cmp.PermCpt.surjectiveOnStalks_spMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T10:38:42.802137+00:00
-- url     : https://prove2.me/submissions/c273ad8c-15bc-43b6-a443-747688dff885

import Mathlib
import Definitions.hex_04.hex_2e.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_CmpPair
import Definitions.hex_84.hex_e1.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_CmpSt
import Definitions.hex_bd.hex_8f.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_PadicIntegersHenselianFiniteResidue
import Definitions.hex_d7.hex_62.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_Proportional
import Definitions.hex_e0.hex_55.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_OpenImmersionCompStructureEqGeneric
import Definitions.hex_7b.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptInteriorGeneric
import Definitions.hex_c5.hex_5f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeTiesDistinctGeneric
import Theorems.hex_7f.hex_25.Thm_GlobalTheory_OneArcCompare_mono_spMap_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial AlgebraicGeometry CategoryTheory NumberField Filter Topology ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cmp
open ReciprocityTheory.ChartRestriction.G.AI.I1 (IsBlockMap pullDeg)
open ReciprocityTheory.ChartRestriction.G.AI.I4 (IsPullHerm imageZ blockFnField)
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cmp GlobalTheory.CompanionTheory.Ar.Cmp.PermCpt
open Limits
namespace GlobalTheory.CompanionTheory.Ar.Cmp.PermCpt
theorem _root_.solution {O F : Type} [CommRing O] [Field F] [CharZero F] [FiniteDimensional ℚ F]
    (β : O →+* F) (h : Mono (spMap β)) : SurjectiveOnStalks (spMap β) := by
  rw [SurjectiveOnStalks.Spec_iff]
  have g := (GlobalTheory.OneArcCompare.mono_spMap_iff β).1 h
  refine RingHom.surjectiveOnStalks_iff_forall_maximal'.2 fun I hI s => ?_
  have hb : I = ⊥ := (Ideal.eq_bot_or_top I).resolve_right hI.ne_top
  subst hb
  obtain ⟨p, q, hq, e⟩ := g s
  refine ⟨p, q, 1, by simp, by simpa using hq, ?_⟩
  simpa [mul_comm] using e
end GlobalTheory.CompanionTheory.Ar.Cmp.PermCpt
