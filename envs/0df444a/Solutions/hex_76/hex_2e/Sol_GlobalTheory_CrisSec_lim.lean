-- Prove2me | solution 1 for GlobalTheory.CrisSec.lim
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:17:21.593215+00:00
-- url     : https://prove2.me/submissions/154462c4-dbef-4ad8-944d-2586510a0833

import Mathlib
import Definitions.hex_5f.hex_84.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TrivIsCr
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_c5.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AcrisTorsionFreeComplete
import Definitions.hex_92.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DeRhamPotSemistable_a8a97212175ac1d0
import Definitions.hex_c4.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AcrisTorsionFreeCompleteFrobeniusProperties
import Definitions.hex_50.hex_94.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PrimePowDvdTiltUniformizerPowAcrisEventually
import Definitions.hex_d9.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFrobeniusSectionAcrisBreuilKisin
import Theorems.hex_81.hex_34.Thm_GlobalTheory_CrisSec_smod_iff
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
open GlobalTheory GlobalTheory.CrisSec
variable {R : Type} [CommRing R] {d : ℕ}
theorem solution {l : ℕ} (hc : IsAdicComplete (Ideal.span {(l : R)}) R) (Y : ℕ → Matrix (Fin d) (Fin d) R)
    (hY : ∀ j, ∃ Z, Y (j + 1) - Y j = (l : R) ^ j • Z) : ∃ L, ∀ j, ∃ Z, L - Y j = (l : R) ^ j • Z := by
  have hent : ∀ i k, ∃ L : R, ∀ n, (l : R) ^ n ∣ L - Y n i k := by
    intro i k
    have hC : ∀ m n, m ≤ n → (l : R) ^ m ∣ Y n i k - Y m i k := by
      intro m n hmn
      induction n, hmn using Nat.le_induction with
      | base => simp
      | succ n hmn ih =>
        obtain ⟨Z, hZ⟩ := hY n
        have e : Y (n + 1) i k - Y m i k = (l : R) ^ n * Z i k + (Y n i k - Y m i k) := by
          have := congrFun (congrFun hZ i) k
          simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at this
          rw [← this]; ring
        rw [e]
        exact dvd_add (dvd_mul_of_dvd_left (pow_dvd_pow _ hmn) _) ih
    obtain ⟨L, hL⟩ := hc.toIsPrecomplete.prec' (fun n => Y n i k) (fun {m n} hmn => by
      rw [smod_iff]
      have := hC m n hmn
      rw [← neg_sub]; exact this.neg_right)
    refine ⟨L, fun n => ?_⟩
    have := (smod_iff l n _ _).1 (hL n)
    rw [← neg_sub]; exact this.neg_right
  choose L hL using hent
  refine ⟨Matrix.of L, fun j => ?_⟩
  choose Z hZ using fun i k => hL i k j
  exact ⟨Matrix.of Z, by ext i k; simp [hZ]⟩
