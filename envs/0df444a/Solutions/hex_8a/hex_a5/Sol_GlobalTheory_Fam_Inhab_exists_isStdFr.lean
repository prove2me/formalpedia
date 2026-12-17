-- Prove2me | solution 1 for GlobalTheory.Fam.Inhab.exists_isStdFr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:03:55.491948+00:00
-- url     : https://prove2.me/submissions/5113ad7f-7d83-4179-810c-f79949ad9722

import Mathlib
import Definitions.hex_8e.hex_2f.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_LevTrue
import Definitions.hex_69.hex_37.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TwArgs
import Definitions.hex_85.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TwistedArgsColumnHeq
import Definitions.hex_b4.hex_ed.Def_Formalism_LocalToGlobal_BaseRankEqOfRealisation
import Definitions.hex_43.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TopReadOfTrueQ
import Theorems.hex_b3.hex_3f.Thm_GlobalTheory_Fam_Inhab_isStdFr_stdFr
import Theorems.hex_ea.hex_95.Thm_GlobalTheory_Fam_Inhab_isOrd_xPos
import Theorems.hex_d4.hex_9d.Thm_GlobalTheory_Fam_Inhab_isOrd_zPos
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SeeSaw GlobalTheory.StepData GlobalTheory.SymChain GlobalTheory.LocMod GlobalTheory.MiS GlobalTheory.MiTop GlobalTheory.Fam GlobalTheory.Mem.Col2 ValuativeRel IsLocalRing
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Fam GlobalTheory.Fam.Inhab
open GlobalTheory.SymBridge
variable {k : Type} [Field k] {N : ℕ} {Y : Type} [Fintype Y] [DecidableEq Y]
namespace GlobalTheory.Fam.Inhab
theorem _root_.solution (k : Type) [Field k] (κ τ l j : ℕ) :
    (∃ F : GlobalTheory.LocMod.Frame k (κ + j + j * τ) (XIx (Fin κ) (Fin τ) j), IsStdFr xPos F) ∧
      ∃ F : GlobalTheory.LocMod.Frame k (κ + l + j * τ) (Ix (Fin κ ⊕ Fin l) (Fin τ) j), IsStdFr zPos F :=
  ⟨⟨_, isStdFr_stdFr (isOrd_xPos κ τ j)⟩, ⟨_, isStdFr_stdFr (isOrd_zPos κ τ l j)⟩⟩
end GlobalTheory.Fam.Inhab
