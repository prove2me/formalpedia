-- Prove2me | solution 1 for GlobalTheory.T.local_lattice_indicator_fourier
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:04:09.270794+00:00
-- url     : https://prove2.me/submissions/4c815fc7-52a0-478b-b33c-1c18cb45f85b

import Mathlib
import Definitions.hex_70.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalLatticeIndicatorFourier
import Mathlib
import Definitions.hex_72.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSelfDualFor
import Definitions.hex_7a.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalLatticeIndicatorFourierStatement
import Theorems.hex_11.hex_13.Thm_GlobalTheory_WeylFour_IndOSelf_indO_self_fourier
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.WeylFour
open scoped GlobalTheory.VacAny
set_option maxHeartbeats 1000000
theorem solution : ∀ (F : Type) [Field F] [NumberField F] (ψ : AddChar (AF F) ℂ), IsStd ψ → ∀ (v : Pl F) (κ : Type) [Fintype κ],
    GlobalTheory.SympChange.indO (κ := κ) v ∈ SB (κ → Fv F v) ∧
    (PsiUnr ψ v → fourV ψ v (GlobalTheory.SympChange.indO (κ := κ) v) = GlobalTheory.SympChange.indO v) := by
  first | exact @GlobalTheory.WeylFour.IndOSelf.indO_self_fourier | exact GlobalTheory.WeylFour.IndOSelf.indO_self_fourier | (intros; apply GlobalTheory.WeylFour.IndOSelf.indO_self_fourier <;> assumption)
