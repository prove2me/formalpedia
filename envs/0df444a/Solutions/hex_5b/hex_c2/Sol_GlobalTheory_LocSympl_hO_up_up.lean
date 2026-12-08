-- Prove2me | solution 1 for GlobalTheory.LocSympl.hO_up_up
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-08T00:39:45.718116+00:00
-- url     : https://prove2.me/submissions/1e73fa68-250b-4507-a6b4-b50f479ff3c5

import Mathlib
import Definitions.hex_2f.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ExistsUnitarySupportedAtPlaceOfMulEqIdem
import Definitions.hex_fb.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PlacesToAdeles
import Definitions.hex_e9.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_FinTensMemLatO
import Definitions.hex_0a.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeisenbergFrameHalfInverse
import Theorems.hex_f6.hex_4f.Thm_P2M_GlobalTheory_LocSympl_conj___mul___c77c9f1d869d
import Theorems.hex_86.hex_b0.Thm_Formalism_MainNotions_Lnk_up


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
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LocSympl
variable {D : D7} {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {Y Y' : Type} [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y']
namespace GlobalTheory.LocSympl
theorem _root_.solution (p : Place D k) {S T : HSp D} (FS : Frame k S.rank Y') (FT : Frame k T.rank Y) (x y : Matrix Y Y' k) :
    hO S T (p.up FS FT x) (p.up FS FT y) = 0 := by
  unfold hO
  refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun c _ =>
    Finset.sum_eq_zero fun d _ => ?_
  show incA D _ * cA D (p.ι _) * incA D _ * p.ι _ = 0
  rw [show ∀ A B C E' : AE D, A * C * B * E' = A * B * (C * E') from fun _ _ _ _ => by ring, conj_ι_mul_ι, mul_zero]
end GlobalTheory.LocSympl
