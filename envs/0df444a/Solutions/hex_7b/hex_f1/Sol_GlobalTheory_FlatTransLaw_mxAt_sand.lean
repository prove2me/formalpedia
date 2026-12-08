-- Prove2me | solution 1 for GlobalTheory.FlatTransLaw.mxAt_sand
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-08T00:52:42.741488+00:00
-- url     : https://prove2.me/submissions/638ff21d-77ed-458d-97b2-725fac2076be

import Mathlib
import Definitions.hex_2f.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ExistsUnitarySupportedAtPlaceOfMulEqIdem
import Definitions.hex_fb.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PlacesToAdeles
import Definitions.hex_be.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LocalFlatMapFreeEntryTranslationLawsBesselToJaco
import Theorems.hex_c7.hex_c9.Thm_P2M_GlobalTheory_FlatTransLaw___mem_d50f7bd31902
import Theorems.hex_22.hex_f1.Thm_GlobalTheory_FlatTransLaw_sand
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
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FlatTransLaw
variable {D : D7} {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable (p : Place D k) {ρ : ℕ} {s : k} {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] {c : ℕ}
  {B : BesLev D ρ} {FA : Frame k B.A.rank n'} {F₀ : Frame k B.V₀.rank (n' ⊕ Unit)}
  {FV : Frame k B.V.rank (n' ⊕ Fin (c + 1))}
  {J : JacLev D ρ} {G₀ : Frame k J.W₀.rank n} {FW : Frame k J.W.rank (n ⊕ Fin c)}
namespace GlobalTheory.FlatTransLaw
theorem _root_.solution (r : n ⊕ Fin c) (q : n' ⊕ Fin (c + 1)) (a : k) {m m' : ℕ} (N : Mx D m J.W.rank)
    (N' : Mx D B.V.rank m') : GlobalTheory.FinPl.MxAt (fun _ => True) (N ⬝ p.up FV FW (Matrix.single r q a) ⬝ N') := by
  intro i j
  rw [sand]
  exact ι_mem p _
end GlobalTheory.FlatTransLaw
