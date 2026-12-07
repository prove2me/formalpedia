-- Prove2me | solution 1 for GlobalTheory.FlatTransLaw.col_coord
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-07T21:58:30.748238+00:00
-- url     : https://prove2.me/submissions/9c8e6910-6055-414b-8b29-6e4528cc09c1

import Mathlib
import Definitions.hex_2f.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ExistsUnitarySupportedAtPlaceOfMulEqIdem
import Definitions.hex_fb.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PlacesToAdeles
import Definitions.hex_be.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LocalFlatMapFreeEntryTranslationLawsBesselToJaco

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory Matrix ValuativeRel GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.LocMod
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FlatTransLaw
variable {D : D7} {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {Y Y' : Type} [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y']
namespace GlobalTheory.FlatTransLaw
theorem _root_.solution {N : ℕ} (F : Frame k N Y) (j : Y) (c : k) (v : Fin N → k) (h : ∀ r, F.β r j = c * v r) (q : Y) :
    c * ∑ t, F.γ q t * v t = if q = j then 1 else 0 := by
  have h1 := congrFun (congrFun F.γβ q) j
  rw [Matrix.mul_apply, Matrix.one_apply] at h1
  rw [← h1, Finset.mul_sum]
  exact Finset.sum_congr rfl fun t _ => by rw [h]; ring
end GlobalTheory.FlatTransLaw
