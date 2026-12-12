-- Prove2me | solution 1 for GlobalTheory.Fam.Inhab.not_isStdFr_neg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T12:25:16.445231+00:00
-- url     : https://prove2.me/submissions/87cff27d-a99d-4692-8333-bd37bd960d0b

import Mathlib
import Definitions.hex_8e.hex_2f.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_LevTrue
import Definitions.hex_69.hex_37.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TwArgs
import Definitions.hex_85.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TwistedArgsColumnHeq
import Definitions.hex_b4.hex_ed.Def_Formalism_LocalToGlobal_BaseRankEqOfRealisation
import Definitions.hex_43.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TopReadOfTrueQ
import Theorems.hex_8d.hex_62.Thm_GlobalTheory_Fam_Inhab_isStdFr_unique
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_50.hex_e6.Thm_GlobalTheory_GLq_LabelModel_pos
import Theorems.hex_b7.hex_b6.Thm_GlobalTheory_IndefiniteRowSideFullHecke_IsotypicSignedParameters_IsFdegPar_pos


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
theorem _root_.solution [Nonempty Y] (h2 : (2 : k) ≠ 0) {pos : Y → ℕ} {F : GlobalTheory.LocMod.Frame k N Y} (h : IsStdFr pos F) :
    ¬ IsStdFr pos (negFr F) := fun h' => by
  have hβ : -F.β = F.β := isStdFr_unique h' h
  obtain ⟨e, -, hF⟩ := h
  obtain ⟨a⟩ := ‹Nonempty Y›
  have h1 : -F.β (e a) a = F.β (e a) a := congrFun (congrFun hβ (e a)) a
  have h0 : F.β (e a) a = 1 := by rw [hF]; exact Matrix.one_apply_eq (e a)
  rw [h0] at h1
  exact h2 (by linear_combination -h1)
end GlobalTheory.Fam.Inhab
