-- Prove2me | solution 1 for GlobalTheory.LocGrp.suppAt_of_sandwich
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-08T00:01:03.788085+00:00
-- url     : https://prove2.me/submissions/bf4545fa-6075-4dae-b773-6b58d0c141ea

import Mathlib
import Definitions.hex_2f.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ExistsUnitarySupportedAtPlaceOfMulEqIdem
import Definitions.hex_fb.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PlacesToAdeles
import Definitions.hex_bd.hex_69.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FlagUnipotentFourierJacobiGroupStructure
import Definitions.hex_2a.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceLocalGroupElementsJacobiBessel
import Theorems.hex_1c.hex_77.Thm_GlobalTheory_LocGrp_suppAt_iff
import Theorems.hex_db.hex_ee.Thm_GlobalTheory_Idele_smul_mul
import Theorems.hex_9c.hex_9c.Thm_GlobalTheory_WeilTieCompare_suppAt_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory Matrix ValuativeRel GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.LocMod
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.LocGrp
variable {D : D7} {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (p : Place D k)
namespace GlobalTheory.LocGrp
theorem _root_.solution {S T : HSp D} {e : AE D} {g : GA D S} {h : GA D T} (hh : SuppAt e T h)
    (A : Mx D S.rank T.rank) (B : Mx D T.rank S.rank) (hg : mt S g - 1 = A ⬝ (mt T h - 1) ⬝ B) : SuppAt e S g := by
  rw [suppAt_iff] at hh ⊢
  rw [hg, ← Matrix.smul_mul, ← Matrix.mul_smul, hh]
end GlobalTheory.LocGrp
