-- Prove2me | solution 1 for GlobalTheory.TraceConjugationCover.tup_mul_smul
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T05:45:34.802652+00:00
-- url     : https://prove2.me/submissions/77eced04-f626-49c3-997a-0a52703989d5

import Mathlib
import Definitions.hex_03.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TupMemLatT
import Definitions.hex_0b.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ScaledProductSpanLatticeStableGaloisRepTuple
import Theorems.hex_13.hex_45.Thm_GlobalTheory_TraceConjugationCover_zOm_smul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP GlobalTheory.MemLoc GlobalTheory.Pst GlobalTheory.BKLim GlobalTheory.Cong Matrix
open scoped Formalism.Per NNReal
noncomputable section
open GlobalTheory GlobalTheory.TraceConjugationCover
theorem solution {l : ℕ} [Fact l.Prime] {Γ : Type} [Group Γ] {a m : ℕ}
    (ρs : Fin m → (Γ →* GL (Fin a) (Om l))) (g : Γ) (c : ℤ_[l]) (x : Fin m → Matrix (Fin a) (Fin a) (Om l)) :
    tup ρs g * (c • x) = c • (tup ρs g * x) := by
  rw [← zOm_smul, ← zOm_smul]
  funext k
  simp [Pi.mul_apply, Pi.smul_apply, Matrix.mul_smul]
