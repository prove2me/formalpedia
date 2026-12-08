-- Prove2me | solution 1 for GlobalTheory.FinPl.OffModel.offDat_empty
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-08T01:31:49.171582+00:00
-- url     : https://prove2.me/submissions/91c5b5ec-1ce7-4739-90b9-5897eeded378

import Mathlib
import Definitions.hex_95.hex_45.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_CombAtSingleZero
import Definitions.hex_72.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HermitianLinkMapAdditiveRationalEquivariant
import Definitions.hex_71.hex_5b.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ExistsRamNeZero
import Theorems.hex_24.hex_1e.Thm_GlobalTheory_FinPl_OffModel_pair_empty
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
namespace GlobalTheory.FinPl.OffModel
theorem _root_.solution (d : Dat D u) (j : ℕ) (hj : (D.sp.X j).rank = 0) [Nonempty ι] : IsEmpty (OffDat d k ι) :=
  ⟨fun o => by
    haveI : IsEmpty (Fin (D.sp.X j).rank) := by rw [hj]; infer_instance
    exact pair_empty.false (o.Q j (Classical.arbitrary ι))⟩
end GlobalTheory.FinPl.OffModel
