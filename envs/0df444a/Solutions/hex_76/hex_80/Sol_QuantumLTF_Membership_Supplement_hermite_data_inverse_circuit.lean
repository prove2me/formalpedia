-- Prove2me | solution 1 for QuantumLTF.Membership.Supplement.hermite_data_inverse_circuit
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-03T18:55:52.217039+00:00
-- url     : https://prove2.me/submissions/249b48e4-88d4-4d94-aff9-bac72dc0018e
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
import Theorems.hex_1e.hex_95.Thm_QuantumLTF_Membership_Supplement_clean_one_register_qht
import Theorems.hex_05.hex_4f.Thm_QuantumLTF_Membership_Supplement_parallel_clean_inverse_qht
import Theorems.hex_45.hex_b8.Thm_section5_qex_discretization_half_budget
open QAlgorithms QuantumLTF.Membership QuantumLTF.Example QuantumLTF.Membership.Supplement Classical
private theorem local_label_value {n : ℕ} (w x : EuclideanSpace ℝ (Fin n)) :
    ((ltf w 0 x : ℤ):ℂ) = if decide (ltf w 0 x = -1) then -1 else 1 := by
  unfold ltf sgn
  simp only [sub_zero]
  by_cases h : 0 ≤ inner ℝ w x
  · simp [h,not_lt_of_ge h]
  · simp [h,lt_of_not_ge h]
private theorem local_grid_norm {n q : ℕ} :
    ‖(WithLp.toLp 2 (section5_grid_amplitude (n := n) (q := q)) :
      EuclideanSpace ℂ (Qubits (n*q)))‖ = 1 := by
  have hpos (x : Qubits (n*q)) : 0 < gridWeight x := Real.exp_pos _
  have hZ : 0 < ∑ z : Qubits (n*q), gridWeight z :=
    Finset.sum_pos (fun z _ => hpos z) Finset.univ_nonempty
  have hsq : ‖(WithLp.toLp 2 (section5_grid_amplitude (n := n) (q := q)) :
      EuclideanSpace ℂ (Qubits (n*q)))‖^2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [section5_grid_amplitude, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (div_nonneg (hpos _).le hZ.le)]
    rw [← Finset.sum_div,div_self hZ.ne']
  nlinarith [norm_nonneg (WithLp.toLp 2 (section5_grid_amplitude (n := n) (q := q)) :
      EuclideanSpace ℂ (Qubits (n*q)))]

private theorem local_phase_norm {n q : ℕ} (w : EuclideanSpace ℝ (Fin n)) :
    ‖(WithLp.toLp 2 (fun x : Qubits (n*q) =>
      (ltf w 0 (gridPoint x):ℂ)*section5_grid_amplitude x) :
      EuclideanSpace ℂ (Qubits (n*q)))‖ = 1 := by
  have hn : ∀ x : Qubits (n*q), ‖(ltf w 0 (gridPoint x):ℂ)*section5_grid_amplitude x‖ =
      ‖section5_grid_amplitude x‖ := by
    intro x
    rw [norm_mul,local_label_value]
    split_ifs <;> simp
  have hsq : ‖(WithLp.toLp 2 (fun x : Qubits (n*q) =>
      (ltf w 0 (gridPoint x):ℂ)*section5_grid_amplitude x) :
      EuclideanSpace ℂ (Qubits (n*q)))‖^2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [hn]
    exact (EuclideanSpace.norm_sq_eq (WithLp.toLp 2 (section5_grid_amplitude (n := n) (q := q)))).symm.trans
      (by rw [local_grid_norm]; norm_num)
  nlinarith [norm_nonneg (WithLp.toLp 2 (fun x : Qubits (n*q) =>
      (ltf w 0 (gridPoint x):ℂ)*section5_grid_amplitude x) :
      EuclideanSpace ℂ (Qubits (n*q)))]

set_option maxHeartbeats 600000
private lemma coeff_triangle {I : Type*} [Fintype I] (x y z : I → ℂ) :
    Real.sqrt (∑ i, ‖x i-z i‖^2) ≤
      Real.sqrt (∑ i, ‖x i-y i‖^2) + Real.sqrt (∑ i, ‖y i-z i‖^2) := by
  let X : EuclideanSpace ℂ I := WithLp.toLp 2 x
  let Y : EuclideanSpace ℂ I := WithLp.toLp 2 y
  let Z : EuclideanSpace ℂ I := WithLp.toLp 2 z
  have hn (a b : EuclideanSpace ℂ I) : ‖a-b‖ = Real.sqrt (∑ i, ‖a i-b i‖^2) := by
    have he := EuclideanSpace.norm_sq_eq (a-b)
    exact (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp (he.trans (Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)).symm)
  simpa only [hn] using (norm_sub_le_norm_sub_add_norm_sub X Y Z)
theorem solution :
    ∃ C : ℝ, 0 < C ∧ ∃ C' : ℝ, 0 < C' ∧
      ∀ (n D : ℕ) (η : ℝ), 1 ≤ n → 2 ≤ D → 0 < η → η < 1 / 2 → Real.log (4 * n / η) < D →
      ∀ q : ℕ,
        64 * (n : ℝ) ^ 2 * (D + 1) ≤ 2 ^ q →
        20736 * (n : ℝ) ^ 2 * (D + 1) / η ^ 2 ≤ 2 ^ q →
        165888 * (n : ℝ) / η ^ 4 ≤ 2 ^ q →
        4 / Real.pi * Real.log (12 * Real.sqrt (2 * n) / η) ≤ 2 ^ q →
        C * (D : ℝ) ^ (9 / 4 : ℝ) * (4 * n / η) ^ (13 / 4 : ℝ) ≤ 2 ^ q →
        ∃ (a : ℕ) (V : Circuit gates12 (n*q+a)),
          (V.size : ℝ) ≤ C' * n * Real.log (2 ^ q) ^ 3 * Real.log (4 * n / η) ∧
          ∀ w : EuclideanSpace ℝ (Fin n), ‖w‖ = 1 →
            projDist n q a D w (act V.unitary (WithLp.toLp 2 fun z : Qubits (n*q+a) =>
              if ∀ j : Fin a, z (Fin.natAdd (n*q) j) = false
              then section5_qex_phase_input w q (z ∘ Fin.castAddEmb a) else 0)) ≤ η := by
  classical
  obtain ⟨Cg,Cs,hCg,hCs,hqht⟩ := clean_one_register_qht
  refine ⟨Cg,hCg,Cs,hCs,?_⟩
  intro n D η hn hD hη hη' hlog q hsize hsize₂ hsize₃ hsize₄ hsize₅
  have hnR : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hDreal : (D:ℝ) ≤ (2:ℝ)^q := by
    have hh : (D:ℝ) ≤ 64*(n:ℝ)^2*(D+1) := by
      have hh' : (D:ℝ) + 1 ≤ 64*(n:ℝ)^2*(D+1) := by
        conv_lhs => rw [← one_mul ((D:ℝ)+1)]
        have hn₂ : (1:ℝ) ≤ (n:ℝ)^2 := by nlinarith
        gcongr <;> nlinarith
      linarith
    exact hh.trans hsize
  have hDM : D ≤ 2^q := by exact_mod_cast hDreal
  have hq : 0 < q := by
    by_contra! h
    have hz : q = 0 := by omega
    subst q
    norm_num at hDM
    omega
  let δ : ℝ := η/(4*n)
  have hden : 0 < 4*(n:ℝ) := by positivity
  have hδ : 0 < δ := div_pos hη hden
  have hδ' : δ < 1/2 := by
    change η/(4*(n:ℝ)) < 1/2
    exact (div_lt_iff₀ hden).mpr (by linarith)
  have hre : 1/δ = 4*(n:ℝ)/η := by
    dsimp [δ]
    field_simp
  obtain ⟨a,U,hUsize,hU⟩ := hqht D q hD hDM δ hδ hδ' (by rwa [hre]) (by rwa [hre])
  obtain ⟨V,hVsize,hV⟩ := parallel_clean_inverse_qht n q a D hn hDM η hη hη' U hU
  refine ⟨n*a,V,?_,?_⟩
  · rw [hre] at hUsize
    calc
      (V.size : ℝ) ≤ (n:ℝ) * U.size := by exact_mod_cast hVsize
      _ ≤ (n:ℝ) * (Cs * Real.log (2^q)^3 * Real.log (4*n/η)) :=
        mul_le_mul_of_nonneg_left hUsize (Nat.cast_nonneg _)
      _ = _ := by ring
  · intro w hw
    let ψ := section5_qex_phase_input w q
    have hψ : ‖ψ‖ ≤ 1 := (local_phase_norm w (q := q)).le
    have hdisc := section5_qex_discretization_half_budget n q D hq (by omega) η hη
      hsize hsize₂ hsize₃ hsize₄ w hw
    have hinv := hV ψ hψ
    let x (α : Fin n → Fin D) := act V.unitary
      (WithLp.toLp 2 fun z : Qubits (n*q+n*a) =>
        if ∀ j : Fin (n*a), z (Fin.natAdd (n*q) j) = false then
          ψ (z ∘ Fin.castAddEmb (n*a)) else 0)
      (Fin.append (flatReg n q fun i => natToBits q (α i)) (fun _ : Fin (n*a) => false))
    let y (α : Fin n → Fin D) := inner ℂ (section5_flat_hermite_tensor n q D α) ψ
    let z (α : Fin n → Fin D) := (hermCoeff w (fun i => (α i : ℕ)) : ℂ)
    unfold projDist
    change Real.sqrt (∑ α, ‖x α-z α‖^2) ≤ η
    exact (coeff_triangle x y z).trans (by linarith only [hinv, hdisc])
