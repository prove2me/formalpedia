-- Prove2me | solution 1 for GlobalTheory.RowTest.halfCoset_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T09:56:44.401664+00:00
-- url     : https://prove2.me/submissions/ed7d1f07-70c5-4771-a973-640648176bbb

import Mathlib
import Definitions.hex_7b.hex_a2.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ExistsMatchOver
import Definitions.hex_d5.hex_15.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FinitePrimesUnder
import Definitions.hex_59.hex_02.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_UnitCharTriangle
import Definitions.hex_07.hex_76.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_MemHalfCosetSelf
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_89.hex_9e.Thm_GlobalTheory_PlaceModel_isHalf_iff
import Theorems.hex_a6.hex_d2.Thm_GlobalTheory_SplitScalar_isHalf_iff
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_1b.hex_8f.Thm_ReciprocityTheory_ChartRestriction_G_FD_MajorantOperators_add_mem
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj
open Formalism.L2.Host (HChar)
open GlobalTheory.IndefiniteRowSideFullHecke.UnitCharTriangle (Tri FieldCond)
open GlobalTheory GlobalTheory.RowTest
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} {G : GridData L sc} {W : G.Weil}
  {K K' : Type} [Field K] [Field K'] {σ : K →+* ℂ} {σ' : K' →+* ℂ}
namespace GlobalTheory.RowTest
theorem _root_.solution {m n : ℕ} {e : AE D} {Λ : AddSubgroup (Mx D m n)} {k : ℕ} {x₀ x : Mx D m n} (h : x ∈ halfCoset e Λ k x₀) :
    halfCoset e Λ k x = halfCoset e Λ k x₀ := by
  obtain ⟨u, hu, hue, rfl⟩ := h
  have hue' := (GlobalTheory.SplitScalar.isHalf_iff e u).1 hue
  ext y
  constructor
  · rintro ⟨v, hv, hve, rfl⟩
    refine ⟨u + v, Λ.add_mem hu hv, (GlobalTheory.SplitScalar.isHalf_iff e _).2 ?_, by rw [smul_add, add_assoc]⟩
    rw [smul_add, hue', (GlobalTheory.SplitScalar.isHalf_iff e v).1 hve]
  · rintro ⟨v, hv, hve, rfl⟩
    refine ⟨v - u, Λ.sub_mem hv hu, (GlobalTheory.SplitScalar.isHalf_iff e _).2 ?_, by rw [smul_sub]; abel⟩
    rw [smul_sub, hue', (GlobalTheory.SplitScalar.isHalf_iff e v).1 hve]
end GlobalTheory.RowTest
