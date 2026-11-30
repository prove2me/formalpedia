-- Prove2me | solution 1 for Formalism.L2.SG.Pf.StabilizerIndexVolumes.inv_mul_mem_of_scaled_entries_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T19:10:29.240622+00:00
-- url     : https://prove2.me/submissions/ec26eb15-ad62-4199-889b-72566d8af6d1

import Mathlib
import Definitions.hex_91.hex_bf.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StabilizerIndexVolumes_StClosed
import Definitions.hex_83.hex_81.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StabilizerIndexVolumes_InvMulMemOfScaledEntriesCongr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.StabilizerIndexVolumes
variable {E : Type} [Field E] [NumberField E] {n : ℕ}
namespace Formalism.L2.SG.Pf.StabilizerIndexVolumes
theorem _root_.solution (W : Matrix (Fin n) (Fin n) E) (H K : Subgroup (Matrix.GeneralLinearGroup (Fin n) E))
    (hHS : (H : Set (Matrix.GeneralLinearGroup (Fin n) E)) ⊆ StSet W) (N0 : ℕ) (hN0 : N0 ≠ 0)
    (hbd : ∀ h ∈ H, ∀ i j, IntE ((N0 : E) * (h : Matrix (Fin n) (Fin n) E) i j)) (N1 : ℕ) (hN1 : N1 ≠ 0)
    (hcg : ∀ a : Matrix.GeneralLinearGroup (Fin n) E, a ∈ StSet W →
      (∀ i j, IntE (((a : Matrix (Fin n) (Fin n) E) i j - (1 : Matrix (Fin n) (Fin n) E) i j) / (N1 : E))) → a ∈ K)
    (h1 h2 : Matrix.GeneralLinearGroup (Fin n) E) (hh1 : h1 ∈ H) (hh2 : h2 ∈ H)
    (c : Fin n → Fin n → 𝓞 E)
    (hc : ∀ k j, ((c k j : 𝓞 E) : E) * ((N0 * N0 * N1 : ℕ) : E) =
      (N0 : E) * (h2 : Matrix (Fin n) (Fin n) E) k j - (N0 : E) * (h1 : Matrix (Fin n) (Fin n) E) k j) :
    h1⁻¹ * h2 ∈ K := by
  have hN0E : (N0 : E) ≠ 0 := by exact_mod_cast hN0
  have hN1E : (N1 : E) ≠ 0 := by exact_mod_cast hN1
  apply hcg _ (hHS (H.mul_mem (H.inv_mem hh1) hh2))
  intro i j
  have hinv := hbd _ (H.inv_mem hh1)
  choose p hp using hinv
  refine ⟨∑ k, p i k * c k j, ?_⟩
  have hsub : ((h1⁻¹ * h2 : Matrix.GeneralLinearGroup (Fin n) E) : Matrix (Fin n) (Fin n) E) - 1 =
      ((h1⁻¹ : Matrix.GeneralLinearGroup (Fin n) E) : Matrix (Fin n) (Fin n) E) *
        ((h2 : Matrix (Fin n) (Fin n) E) - (h1 : Matrix (Fin n) (Fin n) E)) := by
    rw [Matrix.mul_sub, Units.val_mul, Units.inv_mul]
  have hent := congrFun (congrFun hsub i) j
  rw [Matrix.sub_apply] at hent
  have hcast : ((∑ k, p i k * c k j : 𝓞 E) : E) = ∑ k, (p i k : E) * (c k j : E) := by push_cast; rfl
  rw [hent, Matrix.mul_apply, Finset.sum_div, hcast]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hpk := hp i k
  have hck := hc k j
  push_cast at hck
  have hX : ((h1⁻¹ : Matrix.GeneralLinearGroup (Fin n) E) : Matrix (Fin n) (Fin n) E) i k =
      (p i k : E) / N0 := by
    rw [hpk]; field_simp
  have hD : (h2 : Matrix (Fin n) (Fin n) E) k j - (h1 : Matrix (Fin n) (Fin n) E) k j =
      (c k j : E) * (N0 * N1) := by
    have : (N0 : E) * ((h2 : Matrix (Fin n) (Fin n) E) k j - (h1 : Matrix (Fin n) (Fin n) E) k j) =
        (N0 : E) * ((c k j : E) * (N0 * N1)) := by rw [mul_sub, ← hck]; ring
    exact mul_left_cancel₀ hN0E this
  rw [hX, Matrix.sub_apply, hD]
  field_simp
end Formalism.L2.SG.Pf.StabilizerIndexVolumes
