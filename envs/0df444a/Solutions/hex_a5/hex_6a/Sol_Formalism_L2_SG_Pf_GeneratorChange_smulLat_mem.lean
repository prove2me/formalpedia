-- Prove2me | solution 1 for Formalism.L2.SG.Pf.GeneratorChange.smulLat_mem
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T07:44:09.393119+00:00
-- url     : https://prove2.me/submissions/73d475d0-c8c8-48a2-8750-31f862c0b035

import Mathlib
import Definitions.hex_05.hex_b4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LastCoordMem
import Definitions.hex_62.hex_1a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocalDiscriminantIsUnit
import Definitions.hex_a2.hex_ce.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocRealAtOrd
import Definitions.hex_bd.hex_97.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_GeneratorChange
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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.GeneratorChange
open Formalism.MainNotions.S Formalism.MainNotions.S.Loc Formalism.L2.SG.Pf.AtPt
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V] (H : HermSp M V)
open Formalism.L2.SG.Pf.BBTie
variable {r : ℕ}
theorem solution {c : E} {abelian₂ : Submodule M.L.O V} {x : V} (hx : x ∈ H.smulLat c abelian₂) :
    ∃ y ∈ abelian₂, x = c • y := by
  induction hx using Submodule.span_induction with
  | mem z hz => obtain ⟨y, hy, rfl⟩ := hz; exact ⟨y, hy, rfl⟩
  | zero => exact ⟨0, zero_mem _, by rw [smul_zero]⟩
  | add a b _ _ ha hb =>
    obtain ⟨y, hy, rfl⟩ := ha; obtain ⟨y', hy', rfl⟩ := hb
    exact ⟨y + y', add_mem hy hy', by rw [smul_add]⟩
  | smul o a _ ha =>
    obtain ⟨y, hy, rfl⟩ := ha
    refine ⟨o • y, abelian₂.smul_mem o hy, ?_⟩
    rw [Subring.smul_def, Subring.smul_def, smul_smul, smul_smul, mul_comm]
