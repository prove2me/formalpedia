-- Prove2me | solution 1 for Formalism.MainNotions.J.sum_lwP_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T21:27:03.483136+00:00
-- url     : https://prove2.me/submissions/e360d5fa-20b4-4424-8931-e551a16bcaab

import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_d0.hex_be.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_DualPl
import Definitions.hex_1f.hex_c1.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SumLogPrimeFactorsLe
import Theorems.hex_45.hex_33.Thm_Formalism_MainNotions_J_sum_lw_e
import Theorems.hex_99.hex_59.Thm_Formalism_MainNotions_J_finite_places_over
import Theorems.hex_fc.hex_78.Thm_Formalism_MainNotions_J_lw_nonneg
import Theorems.hex_50.hex_cc.Thm_Formalism_MainNotions_J_resChar_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Pointwise
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.J
open Formalism.BasicNotions Formalism.HN
namespace Formalism.MainNotions.J
theorem _root_.solution (D : D7) (p : ℕ) (hp : p.Prime) (S : Finset D.what₂.places.Pl)
    (hS : ∀ w ∈ S, D.what₂.places.resChar w = p) : ∑ w ∈ S, SizeData₂.lwP w ≤ Real.log p := by
  classical
  obtain ⟨T, hT⟩ := finite_places_over (K := D.what₂.LL) p hp
  have h1 : ∑ w ∈ S, SizeData₂.lwP w = ∑ v ∈ S.map D.plEq.toEmbedding, lw D.what₂.LL v := by
    rw [Finset.sum_map]; rfl
  have hsub : S.map D.plEq.toEmbedding ⊆ T := by
    intro v hv
    obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 hv
    rw [hT]
    have := resChar_mem D w
    rw [hS w hw] at this
    exact this
  have h2 : ∑ v ∈ S.map D.plEq.toEmbedding, lw D.what₂.LL v ≤ ∑ v ∈ T, lw D.what₂.LL v :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun v _ _ => lw_nonneg v)
  have h3 : ∑ v ∈ T, lw D.what₂.LL v ≤ ∑ v ∈ T, lw D.what₂.LL v * (eWL D.what₂.LL v : ℝ) := by
    refine Finset.sum_le_sum fun v _ => ?_
    have he : 1 ≤ eWL D.what₂.LL v := by
      have h := D.ram_eq (D.plEq.symm v)
      rw [Equiv.apply_symm_apply] at h
      rw [← h]
      exact D.what₂.places.ramIdx_pos _
    have he' : (1 : ℝ) ≤ (eWL D.what₂.LL v : ℝ) := by exact_mod_cast he
    exact le_mul_of_one_le_right (lw_nonneg v) he'
  rw [sum_lw_e p hp T hT] at h3
  linarith
end Formalism.MainNotions.J
