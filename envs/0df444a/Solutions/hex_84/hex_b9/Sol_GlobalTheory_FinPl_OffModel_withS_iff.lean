-- Prove2me | solution 1 for GlobalTheory.FinPl.OffModel.withS_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-08T00:54:06.962959+00:00
-- url     : https://prove2.me/submissions/9f42e966-baa3-40ed-98a0-b2f66b906943

import Mathlib
import Definitions.hex_95.hex_45.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_CombAtSingleZero
import Definitions.hex_72.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HermitianLinkMapAdditiveRationalEquivariant
import Definitions.hex_71.hex_5b.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ExistsRamNeZero
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.LatPair GlobalTheory.SplitWeil GlobalTheory.SeeSaw ValuativeRel IsLocalRing
open scoped TensorProduct Pointwise
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FinPl GlobalTheory.FinPl.OffModel
variable {D : D7} {u : D.what₂.Word} {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {ι : Type}
variable {d : Dat D u} {o : OffDat d k ι}
namespace GlobalTheory.FinPl.OffModel
theorem _root_.solution (S : ∀ j, Col D u j →ₗ[ℂ] Col D u j) :
    ((withS d S).Supp1 ↔ d.Supp1) ∧ ((withS d S).Supp2 ↔ d.Supp2) ∧ ((withS d S).Base ↔ d.Base) :=
  ⟨Iff.rfl, Iff.rfl, ⟨fun h => ⟨h.com, h.st, h.top, h.p, h.pT, h.t, h.x, h.k, h.sBF, h.sFB⟩,
    fun h => ⟨h.com, h.st, h.top, h.p, h.pT, h.t, h.x, h.k, h.sBF, h.sFB⟩⟩⟩
end GlobalTheory.FinPl.OffModel
