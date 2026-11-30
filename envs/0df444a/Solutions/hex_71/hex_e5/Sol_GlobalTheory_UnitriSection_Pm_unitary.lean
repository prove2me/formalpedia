-- Prove2me | solution 1 for GlobalTheory.UnitriSection.Pm_unitary
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T13:23:47.848318+00:00
-- url     : https://prove2.me/submissions/a90ad436-43fb-49af-88dd-9519b2f98645

import Mathlib
import Definitions.hex_a8.hex_5c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_Measures
import Definitions.hex_13.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsContinuousUnitriangularSection
import Theorems.hex_f8.hex_ba.Thm_GlobalTheory_UnitriSection_eich_unitary
import Theorems.hex_e1.hex_62.Thm_GlobalTheory_UnitriSection_sigR_invol
import Theorems.hex_f3.hex_1b.Thm_GlobalTheory_UnitriSection_JR_herm
import Theorems.hex_22.hex_67.Thm_GlobalTheory_UnitriSection_yv_iso
import Theorems.hex_af.hex_29.Thm_GlobalTheory_UnitriSection_yv_w
import Theorems.hex_6d.hex_c0.Thm_GlobalTheory_UnitriSection_cc_cond
import Theorems.hex_64.hex_3d.Thm_GlobalTheory_UnitriSection_Pm_zero
import Theorems.hex_c5.hex_bf.Thm_GlobalTheory_UnitriSection_Pm_succ

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures
open scoped TensorProduct ENNReal
noncomputable section
open GlobalTheory GlobalTheory.UnitriSection
open Matrix
variable {F E : Type} [Field F] [CharZero F] [Field E] [Algebra F E] (R : Type) [CommRing R] [Algebra F R]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) {r : ℕ} (P : Frame E n r) (T : F)
variable {R σ J P T}
variable (x : {p : Fin (r + 1) × Fin (r + 1) // p.1 < p.2} → R ⊗[F] E)
namespace GlobalTheory.UnitriSection
theorem _root_.solution (hσ : ∀ e, σ (σ e) = e) (hJ : IsHermND σ J) (hP : P.IsStd σ J T) (k : ℕ) :
    Formalism.UG.cT (sigR R σ) (Pm R σ J P T x k) * JR R J * Pm R σ J P T x k = JR R J := by
  induction k with
  | zero => simp [Pm_zero, Formalism.UG.cT_one]
  | succ k ih =>
    rw [Pm_succ]
    set M : Matrix (Fin n) (Fin n) (R ⊗[F] E) := if h : k < r + 1 then Mb R σ J P T x ⟨k, h⟩ else 1
    have hM : Formalism.UG.cT (sigR R σ) M * JR R J * M = JR R J := by
      simp only [M]
      split_ifs with hk
      · exact eich_unitary _ _ (sigR_invol R σ hσ) (fun i j => JR_herm R σ J hJ i j) _ _ _
          (yv_iso x hσ hJ hP _) (yv_w x hP _) (cc_cond hσ hJ hP _)
      · simp [Formalism.UG.cT_one]
    rw [Formalism.UG.cT_mul]
    calc Formalism.UG.cT (sigR R σ) (Pm R σ J P T x k) * Formalism.UG.cT (sigR R σ) M * JR R J * (M * Pm R σ J P T x k)
        = Formalism.UG.cT (sigR R σ) (Pm R σ J P T x k) * (Formalism.UG.cT (sigR R σ) M * JR R J * M) *
            Pm R σ J P T x k := by simp only [Matrix.mul_assoc]
      _ = JR R J := by rw [hM, ih]
end GlobalTheory.UnitriSection
