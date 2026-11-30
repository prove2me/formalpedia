-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln34.LevelExpansions.peel1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T11:50:26.284049+00:00
-- url     : https://prove2.me/submissions/55965143-1165-492e-b3fb-93a667cf4bc8

import Mathlib
import Definitions.hex_1a.hex_25.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_PolyExpand
import Theorems.hex_8a.hex_17.Thm_Formalism_MainNotions_N_Ln34_LevelExpansions_Gd_peel
import Theorems.hex_36.hex_db.Thm_Formalism_MainNotions_N_Ln34_LevelExpansions_Fv_anti
import Theorems.hex_44.hex_4f.Thm_Formalism_MainNotions_N_Ln34_LevelExpansions_Gd_Fv
import Theorems.hex_84.hex_7e.Thm_Formalism_MainNotions_N_Ln34_LevelExpansions_Fv_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34 Formalism.MainNotions.N.Ln34.LevelExpansions
open PowerSeries Finset
variable {LL V : Type*} [Field LL] [AddCommGroup V] [Module LL V] {ι : Type*} [Fintype ι]
variable {F : ℤ → Submodule LL V} {h : ℤ} {A : ι → PowerSeries LL} {v : ι → V}
namespace Formalism.MainNotions.N.Ln34.LevelExpansions
theorem _root_.solution {y u : PowerSeries LL} (hy : y = X * u) (hu : IsUnit u) {N : ℕ} {A G : PowerSeries LL}
    {c : ℕ → LL} (hA : A = ∑ k ∈ range N, C (c k) * y ^ k + y ^ N * G)
    (h0 : ∀ i < N, coeff i A = 0) : ∀ k < N, c k = 0 := by
  intro k hk
  have hFC : Gd (Fv LL LL) (N : ℤ) (fun _ : Unit => A) (fun _ => (1 : LL)) :=
    Gd_Fv (fun i hi => by simpa using h0 i hi)
  have hmem := Formalism.MainNotions.N.Ln34.LevelExpansions.Gd.peel (F := Fv LL LL) (v := fun _ : Unit => (1 : LL))
    Fv_anti hy hu N (N : ℤ) (fun _ => A) (fun _ => G) (fun _ k => c k) (fun _ => hA) hFC k hk
  have h1 := Fv_zero hk hmem
  simpa using h1
end Formalism.MainNotions.N.Ln34.LevelExpansions
