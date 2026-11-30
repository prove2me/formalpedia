-- Prove2me | solution 1 for PI.LevelKSplit.W.NCL.H_comm_A
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T19:22:08.890923+00:00
-- url     : https://prove2.me/submissions/3c275d54-8d1d-487d-990f-0809badd27d8

import Mathlib
import Definitions.hex_d0.hex_4b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelSplitting_LevLSubPerp
import Definitions.hex_f9.hex_a1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelSplitting_NCDefs
import Definitions.hex_d4.hex_d5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelSplitting_ToMatrixLin
import Definitions.hex_9a.hex_2d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelSplitting_LeviInfUnipotentEqOne
import Theorems.hex_a0.hex_33.Thm_PI_LevelKSplit_W_NCL_pX_mem
import Theorems.hex_0f.hex_a8.Thm_PI_LevelKSplit_W_NCL_pXv_mem
import Theorems.hex_f7.hex_1b.Thm_PI_LevelKSplit_W_NCL_pV_mem_Wp
import Theorems.hex_3d.hex_b1.Thm_PI_LevelKSplit_W_Glob_H_fix_e
import Theorems.hex_93.hex_38.Thm_PI_LevelKSplit_W_Glob_H_fix_f
import Theorems.hex_15.hex_ba.Thm_PI_LevelKSplit_W_Glob_lin_fix_span
import Theorems.hex_d5.hex_20.Thm_PI_LevelKSplit_W_Glob_spanR_univ
import Theorems.hex_56.hex_fb.Thm_PI_LevelKSplit_W_NCL_decomp
import Theorems.hex_f8.hex_49.Thm_PI_LevelKSplit_W_NCL_h_e_pV
import Theorems.hex_75.hex_31.Thm_PI_LevelKSplit_W_NCL_h_f_pV
import Theorems.hex_9f.hex_ce.Thm_PI_LevelKSplit_W_SemiA_H_fix_e
import Theorems.hex_8b.hex_5e.Thm_PI_LevelKSplit_W_SemiA_H_fix_f
import Theorems.hex_24.hex_bf.Thm_PI_LevelKSplit_W_SemiA_ext_lin


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.LevelKSplit PI.LevelKSplit.W PI.LevelKSplit.W.NCL
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub PI.LevelKSplit.W.NC PI.VolSemiDirect.W
open scoped TensorProduct
variable {F E : Type} [Field F] [Field E] [Algebra F E] (R : Type) [CommRing R] [Algebra F R]
  (σ : E →ₐ[F] E) {M : ℕ} (J : Matrix (Fin M) (Fin M) E) {r : ℕ} (P : Frame E M r) (T : F)
variable {R σ J P T}
variable (R σ J P)
variable {R σ J P}
namespace PI.LevelKSplit.W.NCL
theorem _root_.solution (H : (datR R σ J P T).Hyp) (h u : HA R σ J) (hh : h ∈ Hsub R σ J P)
    (hu : u ∈ Asub R σ J P) : h * u = u * h := by
  obtain ⟨hu1, hW, hF, _⟩ := hu
  have hu1' : UniC R σ J P.e u := hu1.1
  have hhe := PI.LevelKSplit.W.Glob.lin_fix_span h P.e (PI.LevelKSplit.W.Glob.H_fix_e P h hh)
  have hhf := PI.LevelKSplit.W.Glob.lin_fix_span h P.f (PI.LevelKSplit.W.Glob.H_fix_f P h hh)
  apply PI.LevelKSplit.W.SemiA.ext_lin
  intro x
  have hWx : lin R σ J h (pV (datR R σ J P T) x) ∈ Wp R σ J P := by
    refine ⟨fun a => ?_, fun a => ?_⟩
    · rw [← PI.LevelKSplit.W.Glob.H_fix_e P h hh a, hR_lin]; exact h_e_pV H a x
    · rw [← PI.LevelKSplit.W.Glob.H_fix_f P h hh a, hR_lin]; exact h_f_pV H a x
  have uE : lin R σ J u ((datR R σ J P T).pX x) ∈
      Submodule.span (R ⊗[F] E) (Set.range fun a => ratV (F := F) R (P.e a)) := by
    have hx : (datR R σ J P T).pX x ∈ spanR (F := F) R P.e Set.univ := by
      rw [PI.LevelKSplit.W.Glob.spanR_univ]; exact pX_mem x
    have := uni_map_le hu1' Set.univ (fun _ _ _ _ => Set.mem_univ _) (Submodule.mem_map_of_mem hx)
    rw [PI.LevelKSplit.W.Glob.spanR_univ] at this
    exact this
  have uF : lin R σ J u ((datR R σ J P T).pXv x) ∈
      Submodule.span (R ⊗[F] E) (Set.range fun a => ratV (F := F) R (P.f a)) := by
    have hle : spanR (F := F) R P.f Set.univ ≤ (spanR (F := F) R P.f Set.univ).comap (lin R σ J u) := by
      rw [spanR, Submodule.span_le]
      rintro _ ⟨b, _, rfl⟩
      exact hF b
    have hx : (datR R σ J P T).pXv x ∈ spanR (F := F) R P.f Set.univ := by
      rw [PI.LevelKSplit.W.Glob.spanR_univ]; exact pXv_mem x
    have := hle hx
    rw [PI.LevelKSplit.W.Glob.spanR_univ] at this
    exact this
  rw [lin_mul, lin_mul]
  conv_lhs => rw [decomp (datR R σ J P T) x]
  conv_rhs => rw [decomp (datR R σ J P T) x]
  simp only [map_add]
  rw [hW _ (pV_mem_Wp H x), hW _ hWx, hhe _ (pX_mem x), hhf _ (pXv_mem x),
    hhe _ uE, hhf _ uF]
end PI.LevelKSplit.W.NCL
