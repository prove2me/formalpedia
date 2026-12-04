-- Prove2me | solution 1 for QuantumLTF.Membership.Supplement.hermite_phase_postprocessor
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-03T17:22:06.687194+00:00
-- url     : https://prove2.me/submissions/681d9562-b177-478a-a932-a62f9a5539ef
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
import Definitions.hex_28.hex_af.Def_QuantumLTF_Membership_Supplement_thm49_primitives
import Theorems.hex_76.hex_80.Thm_QuantumLTF_Membership_Supplement_hermite_data_inverse_circuit
import Theorems.hex_7e.hex_0f.Thm_QuantumLTF_Membership_Supplement_hadamard_then_data_circuit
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

open Thm49Primitives
set_option maxHeartbeats 650000

private def splitPad (N a : ℕ) : Qubits (N+a) ≃ Qubits N × Qubits a where
  toFun z := (z ∘ Fin.castAddEmb a, fun j => z (Fin.natAdd N j))
  invFun u := Fin.append u.1 u.2
  left_inv z := by
    funext j
    refine Fin.addCases (fun k => ?_) (fun k => ?_) j
    · exact Fin.append_left _ _ _
    · exact Fin.append_right _ _ _
  right_inv u := by
    apply Prod.ext
    · funext j
      exact Fin.append_left _ _ _
    · funext j
      exact Fin.append_right _ _ _

private noncomputable def padVec {N : ℕ} (a : ℕ) (v : EuclideanSpace ℂ (Qubits N)) :
    EuclideanSpace ℂ (Qubits (N+a)) :=
  WithLp.toLp 2 fun z =>
    if ∀ j : Fin a, z (Fin.natAdd N j) = false then v (z ∘ Fin.castAddEmb a) else 0

private lemma padVec_norm {N : ℕ} (a : ℕ) (v : EuclideanSpace ℂ (Qubits N)) :
    ‖padVec a v‖ = ‖v‖ := by
  classical
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    ← Equiv.sum_comp (splitPad N a).symm (fun i => ‖padVec a v i‖^2),
    Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro r _
  let z : Qubits a := fun _ => false
  have ht (s : Qubits a) : ‖padVec a v (Fin.append r s)‖^2 =
      if s = z then ‖v r‖^2 else 0 := by
    have hr : Fin.append r s ∘ Fin.castAddEmb a = r := by
      funext i
      exact Fin.append_left _ _ _
    have hs : (∀ j : Fin a, Fin.append r s (Fin.natAdd N j) = false) ↔ s = z := by
      simp only [Fin.append_right]
      exact ⟨fun h => funext h, fun h j => congrFun h j⟩
    change ‖(if ∀ j : Fin a, Fin.append r s (Fin.natAdd N j) = false
      then v (Fin.append r s ∘ Fin.castAddEmb a) else 0)‖^2 = _
    by_cases h : s = z
    · rw [if_pos (hs.mpr h), if_pos h, hr]
    · rw [if_neg (fun hz => h (hs.mp hz)), if_neg h]
      simp
  change (∑ s : Qubits a, ‖padVec a v (Fin.append r s)‖^2) = _
  rw [Finset.sum_congr rfl (fun s _ => ht s)]
  simp

private lemma phase_sum {n q : ℕ} (w : EuclideanSpace ℝ (Fin n)) (x : Qubits (n*q)) (b : Bool) :
    (∑ t : Bool, hadamard b t * qexKet (q := q) w (Fin.snoc x t)) =
      (1 / Real.sqrt 2 : ℂ) * (if b then section5_qex_phase_input w q x
        else section5_grid_amplitude x) := by
  classical
  have hket (t : Bool) : qexKet (q := q) w (Fin.snoc x t) =
      if t = decide (ltf w 0 (gridPoint x) = -1) then section5_grid_amplitude x else 0 := by
    simp [qexKet, section5_grid_amplitude]
  change _ = (1 / Real.sqrt 2 : ℂ) * (if b then
    (ltf w 0 (gridPoint x) : ℂ) * section5_grid_amplitude x else section5_grid_amplitude x)
  simp_rw [hket, local_label_value w (gridPoint x)]
  rw [Fintype.sum_bool]
  cases b <;> cases h : decide (ltf w 0 (gridPoint x) = -1) <;> simp [hadamard,h,one_div]

private lemma padding_condition {N a : ℕ} (z : Qubits (N+a)) :
    (∀ i : Fin (N+a), i ∉ Set.range (Fin.castAddEmb a : Fin N ↪ Fin (N+a)) → z i = false) ↔
      ∀ j : Fin a, z (Fin.natAdd N j) = false := by
  constructor
  · intro h j
    apply h
    rintro ⟨k,hk⟩
    have hv : k.val = N + j.val := congrArg Fin.val hk
    omega
  · intro h i
    refine Fin.addCases (fun k => ?_) (fun j => ?_) i
    · intro hk
      exact (hk ⟨k,rfl⟩).elim
    · intro _
      exact h j

private lemma act_scale {N : ℕ} (V : Circuit gates12 N) (v : EuclideanSpace ℂ (Qubits N))
    (c : ℂ) (z : Qubits N) :
    act V.unitary (WithLp.toLp 2 fun x => c * v x) z = c * act V.unitary v z := by
  classical
  change (∑ x, V.unitary z x * (c * v x)) = c * ∑ x, V.unitary z x * v x
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun x _ => by ring)

private lemma budget_floor (n D q : ℕ) (η : ℝ)
    (hn : 1 ≤ n) (hD : 2 ≤ D) (hη : 0 < η) (hη' : η < 1 / 2)
    (hq : 64 * (n : ℝ)^2 * (D + 1) ≤ 2^q) :
    (Real.log 2)^4 ≤ (n : ℝ) * Real.log (2^q)^3 * Real.log (4*n/η) := by
  have hnR : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hDR : (2:ℝ) ≤ D := by exact_mod_cast hD
  have hM : (2:ℝ) ≤ 2^q := by
    calc
      (2:ℝ) ≤ 64 * 1^2 * (2+1) := by norm_num
      _ ≤ 64 * (n:ℝ)^2 * (D+1) := by gcongr
      _ ≤ 2^q := hq
  have hp : (0:ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hL := Real.log_le_log (by norm_num : (0:ℝ) < 2) hM
  have hnon : 0 ≤ (n:ℝ) * Real.log (2^q)^3 :=
    mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (hp.le.trans hL) _)
  have hnη : (2:ℝ) ≤ 4*n/η := by
    apply (le_div_iff₀ hη).mpr
    linarith
  have hL' := Real.log_le_log (by norm_num : (0:ℝ) < 2) hnη
  calc
    (Real.log 2)^4 = 1 * (Real.log 2)^3 * Real.log 2 := by ring
    _ ≤ (n : ℝ) * Real.log (2^q)^3 * Real.log (4*n/η) := by gcongr

theorem solution :
    ∃ C : ℝ, 0 < C ∧ ∃ C' : ℝ, 0 < C' ∧
      ∀ (n D : ℕ) (η : ℝ), 2 ≤ D → 0 < η → η < 1 / 2 → Real.log (4 * n / η) < D →
      ∀ q : ℕ,
        64 * (n : ℝ) ^ 2 * (D + 1) ≤ 2 ^ q →
        20736 * (n : ℝ) ^ 2 * (D + 1) / η ^ 2 ≤ 2 ^ q →
        165888 * (n : ℝ) / η ^ 4 ≤ 2 ^ q →
        4 / Real.pi * Real.log (12 * Real.sqrt (2 * n) / η) ≤ 2 ^ q →
        C * (D : ℝ) ^ (9 / 4 : ℝ) * (4 * n / η) ^ (13 / 4 : ℝ) ≤ 2 ^ q →
        ∃ (a : ℕ) (V : Circuit gates12 (n*q+1+a)) (F0 : EuclideanSpace ℂ (Qubits (n*q+a))),
          (V.size : ℝ) ≤ C' * n * Real.log (2 ^ q) ^ 3 * Real.log (4 * n / η) ∧
          ∀ w : EuclideanSpace ℝ (Fin n), ‖w‖ = 1 →
            ∃ Fw : EuclideanSpace ℂ (Qubits (n*q+a)), ‖Fw‖ = 1 ∧
              (∀ (r : Qubits (n*q)) (y : Bool) (s : Qubits a),
                act V.unitary (WithLp.toLp 2 fun z : Qubits (n*q+1+a) =>
                  if ∀ i : Fin (n*q+1+a), i ∉ Set.range (Fin.castAddEmb a : Fin (n*q+1) ↪ Fin (n*q+1+a)) →
                      z i = false
                  then qexKet (q := q) w (z ∘ Fin.castAddEmb a) else 0)
                    (Fin.append (Fin.snoc (α := fun _ => Bool) r y) s) =
                    (1 / Real.sqrt 2 : ℂ) * (if y then Fw (Fin.append r s) else F0 (Fin.append r s))) ∧
              projDist n q a D w Fw ≤ η := by
  classical
  obtain ⟨C,hC,C',hC',hdata⟩ := hermite_data_inverse_circuit
  let k := ((Real.log 2)^4)⁻¹
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hk : 0 < k := inv_pos.mpr (pow_pos hlog _)
  refine ⟨C,hC,C'+k,add_pos hC' hk,?_⟩
  intro n D η hD hη hη' hlogD q hq hq₂ hq₃ hq₄ hq₅
  by_cases hn : 1 ≤ n
  · obtain ⟨a,V,hV,hcoeff⟩ := hdata n D η hn hD hη hη' hlogD q hq hq₂ hq₃ hq₄ hq₅
    obtain ⟨W,hW,hact⟩ := hadamard_then_data_circuit (n*q) a V
    let F0 : EuclideanSpace ℂ (Qubits (n*q+a)) :=
      act V.unitary (padVec a (WithLp.toLp 2 section5_grid_amplitude))
    refine ⟨a,W,F0,?_,?_⟩
    · rw [hW, Nat.cast_add, Nat.cast_one]
      have hbudget := budget_floor n D q η hn hD hη hη' hq
      have hone : 1 ≤ k * ((n:ℝ) * Real.log (2^q)^3 * Real.log (4*n/η)) := by
        calc
          (1:ℝ) = k * (Real.log 2)^4 := (inv_mul_cancel₀ (pow_ne_zero _ hlog.ne')).symm
          _ ≤ _ := mul_le_mul_of_nonneg_left hbudget hk.le
      linarith only [hV, hone, show
        (C'+k) * (n:ℝ) * Real.log (2^q)^3 * Real.log (4*n/η) =
          C' * n * Real.log (2^q)^3 * Real.log (4*n/η) +
            k * ((n:ℝ) * Real.log (2^q)^3 * Real.log (4*n/η)) by ring]
    · intro w hw
      let Fw := act V.unitary (padVec a (section5_qex_phase_input w q))
      refine ⟨Fw,?_,?_,hcoeff w hw⟩
      · change ‖act V.unitary (padVec a (section5_qex_phase_input w q))‖ = 1
        rw [act_norm_of_mem_unitaryGroup (circuit_unitary_mem_unitaryGroup V), padVec_norm]
        exact local_phase_norm w
      · intro r b s
        rw [hact]
        have hbranch (x : Qubits (n*q+a)) :
            (∑ t : Bool, hadamard b t *
              (if ∀ i : Fin (n*q+1+a), i ∉ Set.range (Fin.castAddEmb a : Fin (n*q+1) ↪ Fin (n*q+1+a)) →
                (Fin.append (Fin.snoc (α := fun _ => Bool) (x ∘ Fin.castAddEmb a) t)
                  (fun j => x (Fin.natAdd (n*q) j))) i = false
               then qexKet (q := q) w
                 ((Fin.append (Fin.snoc (α := fun _ => Bool) (x ∘ Fin.castAddEmb a) t)
                  (fun j => x (Fin.natAdd (n*q) j))) ∘ Fin.castAddEmb a)
               else 0)) = (1 / Real.sqrt 2 : ℂ) *
                 (if b then padVec a (section5_qex_phase_input w q) x
                  else padVec a (WithLp.toLp 2 section5_grid_amplitude) x) := by
          simp_rw [padding_condition, Fin.append_right]
          have hp (t : Bool) :
              Fin.append (Fin.snoc (α := fun _ => Bool) (x ∘ Fin.castAddEmb a) t)
                  (fun j => x (Fin.natAdd (n*q) j)) ∘ Fin.castAddEmb a =
                Fin.snoc (α := fun _ => Bool) (x ∘ Fin.castAddEmb a) t := by
            funext i
            exact Fin.append_left _ _ _
          simp_rw [hp]
          by_cases hzero : ∀ j : Fin a, x (Fin.natAdd (n*q) j) = false
          · simp only [if_pos hzero]
            rw [phase_sum]
            cases b <;> simp [padVec, hzero]
          · simp only [if_neg hzero, mul_zero, Finset.sum_const_zero]
            cases b <;> simp [padVec, hzero]
        simp only [PiLp.toLp_apply, hbranch]
        cases b <;> simp only [Bool.false_eq_true, if_false, if_true] <;> exact act_scale V _ _ _
  · have hn0 : n = 0 := by omega
    subst n
    refine ⟨0, [], 0, ?_, ?_⟩
    · simp [Circuit.size]
    · intro w hw
      have hz : w = 0 := Subsingleton.elim _ _
      simp [hz] at hw
