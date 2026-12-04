-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.DefiniteUnitaryAction.rows_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T12:17:26.724852+00:00
-- url     : https://prove2.me/submissions/94398239-eb4e-42a5-8f78-e9874a73a9a9

import Mathlib
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_6e.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_DefiniteUnitaryAction

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.L2.DIV Formalism.IndefR.Links NumberField
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.DefiniteUnitaryAction
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
namespace GlobalTheory.IndefiniteRowSideFullHecke.DefiniteUnitaryAction
theorem _root_.solution (R : RealDat D A Ks) (F : Face D A) (h : R.Char F) :
    IsUnitaryRep R.gE ↔ ∀ (g : G), ∀ x ∈ R.EEat R.triv, ∀ y ∈ R.EEat R.triv,
      Formalism.IndefR.Mult.ipM (R.MY 0) R.ν0 R.fd0
                (Formalism.IndefR.Mult.postOn _ (actL (Yc D 0) (R.βY 0) (R.dat0 R.triv) (R.eG g)) x)
                (Formalism.IndefR.Mult.postOn _ (actL (Yc D 0) (R.βY 0) (R.dat0 R.triv) (R.eG g)) y) =
        Formalism.IndefR.Mult.ipM (R.MY 0) R.ν0 R.fd0 x y := by
  obtain ⟨-, hr, hip⟩ := h.models.HE
  constructor
  · intro hu g x hx y hy
    rw [← hr] at hx hy
    obtain ⟨x, rfl⟩ := hx
    obtain ⟨y, rfl⟩ := hy
    rw [← h.models.gE, ← h.models.gE, ← hip, ← hip, hu]
  · intro hu g x y
    rw [hip, hip, h.models.gE, h.models.gE]
    exact hu g _ (hr ▸ LinearMap.mem_range_self _ x) _ (hr ▸ LinearMap.mem_range_self _ y)
end GlobalTheory.IndefiniteRowSideFullHecke.DefiniteUnitaryAction
