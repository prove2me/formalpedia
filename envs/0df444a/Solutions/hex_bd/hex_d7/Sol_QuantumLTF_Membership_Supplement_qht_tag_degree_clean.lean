-- Prove2me | solution 1 for QuantumLTF.Membership.Supplement.qht_tag_degree_clean
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-05T21:25:55.238088+00:00
-- url     : https://prove2.me/submissions/301515fe-e8a6-4e12-9f95-f24a87dc4580
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_dc.hex_78.Def_QAlgorithms_Defs_Circuit
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12
import Definitions.hex_85.hex_7d.Def_QuantumLTF_Membership_Uncontrolled
import Definitions.hex_73.hex_74.Def_QuantumLTF_Example_qex
import Definitions.hex_97.hex_23.Def_QuantumLTF_Membership_Supplement_ForwardOnly
import Definitions.hex_94.hex_db.Def_QuantumLTF_Membership_Supplement_projDist

import Definitions.hex_b9.hex_72.Def_Section5Verified_Section5DiscretizationLemma


import Definitions.hex_62.hex_f1.Def_QuantumLTF_Example_HermiteModel
import Definitions.hex_ae.hex_fb.Def_QAlgorithms_Defs_Classical
import Definitions.hex_28.hex_af.Def_QuantumLTF_Membership_Supplement_thm49_primitives
import Theorems.hex_97.hex_fd.Thm_QuantumLTF_Membership_Supplement_qht_tag_degree_basis

open QAlgorithms QuantumLTF.Membership QuantumLTF.Example QuantumLTF.Membership.Supplement Classical
open Thm49Primitives
set_option autoImplicit false
set_option maxHeartbeats 850000
theorem solution :
    ∃ Cg Cs : ℝ, 0 < Cg ∧ 0 < Cs ∧
      ∀ D q : ℕ, 2 ≤ D → D ≤ 2^q →
      ∀ δ : ℝ, 0 < δ → δ < 1/2 → Real.log (1/δ) < D →
        Cg*(D:ℝ)^(9/4:ℝ)*(1/δ)^(13/4:ℝ) ≤ (2:ℝ)^q →
        ∃ a₀ : ℕ, ∀ a : ℕ, a₀ ≤ a → ∃ W : Circuit gates12 (q+(q+a)),
          (W.size : ℝ) ≤ Cs*Real.log ((2:ℝ)^q)^3*Real.log (1/δ) ∧
          ∀ c : Fin D → ℂ, (∑ k, ‖c k‖^2) = 1 →
            let tagged := ∑ k : Fin D, c k • (WithLp.toLp 2 fun z : Qubits (q+(q+a)) =>
              if z ∘ Fin.castAddEmb (q+a) = natToBits q k ∧
                (∀ j : Fin a, z (Fin.natAdd q (Fin.natAdd q j)) = false) then
                discreteHermiteKet q k (fun j => z (Fin.natAdd q (j.castAdd a))) else 0)
            let erased := ∑ k : Fin D, c k • (WithLp.toLp 2 fun z : Qubits (q+(q+a)) =>
              if ∀ j : Fin (q+a), z (Fin.natAdd q j) = false then
                discreteHermiteKet q k (z ∘ Fin.castAddEmb (q+a)) else 0)
            ‖act W.unitary erased - tagged‖ ≤ δ/2 := by
  obtain ⟨Cg,Cs,hCg,hCs,h⟩ := qht_tag_degree_basis
  refine ⟨Cg,Cs,hCg,hCs,?_⟩
  intro D q hD hDq δ hδ hδ' hlog hgrid
  obtain ⟨a₀, ha₀⟩ := h D q hD hDq δ hδ hδ' hlog hgrid
  refine ⟨a₀, ?_⟩
  intro a ha
  obtain ⟨W, hWsize, hW⟩ := ha₀ a ha
  refine ⟨W, hWsize, ?_⟩
  intro c hc tagged erased
  let T (k : Fin D) : EuclideanSpace ℂ (Qubits (q+(q+a))) :=
    WithLp.toLp 2 fun z =>
      if z ∘ Fin.castAddEmb (q+a) = natToBits q k ∧
        (∀ j : Fin a, z (Fin.natAdd q (Fin.natAdd q j)) = false) then
        discreteHermiteKet q k (fun j => z (Fin.natAdd q (j.castAdd a))) else 0
  let I (k : Fin D) : EuclideanSpace ℂ (Qubits (q+(q+a))) :=
    WithLp.toLp 2 fun z =>
      if ∀ j : Fin (q+a), z (Fin.natAdd q j) = false then
        discreteHermiteKet q k (z ∘ Fin.castAddEmb (q+a)) else 0
  let e (k : Fin D) := act W.unitary (I k) - T k
  let aerr : ℝ := δ / (2 * Real.sqrt D)
  have he (k : Fin D) : ‖e k‖ ≤ aerr := hW k
  have haerr : 0 ≤ aerr := by dsimp [aerr]; positivity
  have hsum : ∑ k : Fin D, ‖c k‖ ≤ Real.sqrt D := by
    have hh := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin D))
      (fun k => ‖c k‖) (fun _ => (1 : ℝ))
    simpa only [mul_one, hc, Real.sqrt_one, one_mul, one_pow, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using hh
  have hdpos : 0 < (D:ℝ) := by exact_mod_cast (show 0 < D by omega)
  change ‖act W.unitary (∑ k, c k • I k) - ∑ k, c k • T k‖ ≤ δ/2
  rw [act_sum, ← Finset.sum_sub_distrib]
  simp_rw [act_smul, ← smul_sub]
  change ‖∑ k : Fin D, c k • e k‖ ≤ δ/2
  calc
    _ ≤ ∑ k : Fin D, ‖c k • e k‖ := norm_sum_le _ _
    _ ≤ ∑ k : Fin D, ‖c k‖ * aerr := by
      apply Finset.sum_le_sum
      intro k _
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (he k) (norm_nonneg _)
    _ = (∑ k : Fin D, ‖c k‖) * aerr := (Finset.sum_mul ..).symm
    _ ≤ Real.sqrt D * aerr := mul_le_mul_of_nonneg_right hsum haerr
    _ = δ/2 := by
      dsimp [aerr]
      field_simp [ne_of_gt (Real.sqrt_pos.2 hdpos)]
