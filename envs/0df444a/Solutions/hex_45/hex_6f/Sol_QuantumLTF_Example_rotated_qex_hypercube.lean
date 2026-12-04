-- Prove2me | solution 1 for QuantumLTF.Example.rotated_qex_hypercube
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-03T10:43:01.844244+00:00
-- url     : https://prove2.me/submissions/9f2d5960-f142-4d30-9605-d78397c57f58
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_73.hex_74.Def_QuantumLTF_Example_qex
import Theorems.hex_56.hex_8b.Thm_QuantumLTF_Example_lemma_5_6
import Theorems.hex_33.hex_22.Thm_QuantumLTF_Membership_lemma_2_1
import Theorems.hex_2a.hex_99.Thm_QuantumLTF_Example_haar_averaged_hard_grid

open QAlgorithms QuantumLTF.Example QuantumLTF.Membership Classical
namespace QuantumLTF.Example

private noncomputable def splitLabel (N : ℕ) :
    Qubits (N+1) ≃ Qubits N × Bool where
  toFun z := (Fin.init z,z (Fin.last N))
  invFun p := Fin.snoc p.1 p.2
  left_inv z := Fin.snoc_init_self z
  right_inv p := by apply Prod.ext <;> simp

private noncomputable def label {n q : ℕ} (w : EuclideanSpace ℝ (Fin n)) (x : Qubits (n*q)) :=
  decide (ltf w 0 (gridPoint x) = -1)

private noncomputable def gridMass {n q : ℕ} (x : Qubits (n*q)) : ℝ :=
  gridWeight x / ∑ z : Qubits (n*q), gridWeight z

private theorem gridMass_nonneg {n q : ℕ} (x : Qubits (n*q)) :
    0 ≤ gridMass (n := n) (q := q) x := by
  have hp (z : Qubits (n*q)) : 0 < gridWeight z := Real.exp_pos _
  exact div_nonneg (hp x).le (Finset.sum_nonneg fun z _ => (hp z).le)

private theorem sum_gridMass {n q : ℕ} :
    (∑ x : Qubits (n*q), gridMass (n := n) (q := q) x) = 1 := by
  have hp (z : Qubits (n*q)) : 0 < gridWeight z := Real.exp_pos _
  have hZ : 0 < ∑ x : Qubits (n*q), gridWeight x :=
    Finset.sum_pos (fun x _ => hp x) Finset.univ_nonempty
  unfold gridMass
  rw [← Finset.sum_div, div_self hZ.ne']

private theorem qex_coord {n q : ℕ} (w : EuclideanSpace ℝ (Fin n)) (x : Qubits (n*q)) (t : Bool) :
    qexKet (q := q) w (Fin.snoc x t) =
       if t = label w (q := q) x then (Real.sqrt (gridMass (n := n) (q := q) x) : ℂ) else 0 := by
  by_cases hw : ltf w 0 (gridPoint x) = -1 <;> cases t <;>
    simp [qexKet, label, gridMass, hw]

private theorem qex_norm {n q : ℕ} (w : EuclideanSpace ℝ (Fin n)) :
    ‖qexKet (q := q) w‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, EuclideanSpace.norm_sq_eq]
  let g (z : Qubits (n*q+1)) := ‖qexKet (q := q) w z‖ ^ 2
  change (∑ z, g z) = 1
  rw [← Equiv.sum_comp (splitLabel (n*q)).symm g, Fintype.sum_prod_type]
  have hterm (x : Qubits (n*q)) :
      (∑ t : Bool, g ((splitLabel (n*q)).symm (x,t))) = gridMass (n := n) (q := q) x := by
    simp only [Fintype.sum_bool]
    change g (Fin.snoc x true) + g (Fin.snoc x false) = _
    dsimp only [g]
    rw [qex_coord, qex_coord]
    cases h : label w (q := q) x <;> simp [h, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (gridMass_nonneg (n := n) (q := q) x)]
  simp_rw [hterm]
  exact sum_gridMass

noncomputable def finiteDisagreement {n q : ℕ} (w v : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ x : Qubits (n*q), if label w (q := q) x ≠ label v (q := q) x then
    gridMass (n := n) (q := q) x else 0

theorem qex_squared_distance {n q : ℕ} (w v : EuclideanSpace ℝ (Fin n)) :
    ‖qexKet (q := q) w - qexKet (q := q) v‖^2 = 2 * finiteDisagreement (q := q) w v := by
  rw [EuclideanSpace.norm_sq_eq]
  let g (z : Qubits (n*q+1)) := ‖(qexKet (q := q) w - qexKet (q := q) v) z‖ ^ 2
  change (∑ z, g z) = _
  rw [← Equiv.sum_comp (splitLabel (n*q)).symm g, Fintype.sum_prod_type]
  unfold finiteDisagreement
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  simp only [Fintype.sum_bool]
  change g (Fin.snoc x true) + g (Fin.snoc x false) = _
  simp only [g, PiLp.sub_apply, qex_coord]
  cases hw : label w (q := q) x <;> cases hv : label v (q := q) x <;>
    simp [hw, hv, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (gridMass_nonneg (n := n) (q := q) x)] <;> ring

/-- Choose all QEX extensions jointly so that operator distances are controlled by grid disagreement. -/
theorem finite_extension_bound {n q d : ℕ} (w : SignString d → EuclideanSpace ℝ (Fin n)) :
    ∃ U : SignString d → Matrix (Qubits (n*q+1)) (Qubits (n*q+1)) ℂ,
      (∀ z, IsQEX (q := q) (w z) (U z)) ∧
      ∀ z z', specNorm (U z - U z') ≤ 4 * Real.sqrt (finiteDisagreement (q := q) (w z) (w z')) := by
  let ψ (z : SignString d) := qexKet (q := q) (w z)
  let z0 : Qubits (n*q+1) := fun _ => false
  have hψ (z : SignString d) : ‖ψ z‖ = 1 := qex_norm _
  have ho (z : SignString d) :
      (inner ℂ (ket z0) (ψ z)).im = 0 ∧ (inner ℂ (ket z0) (ψ z)).re ∈ Set.Icc 0 1 := by
    have hc : inner ℂ (ket z0) (ψ z) = ψ z z0 := by
      simp [ket, EuclideanSpace.inner_single_left]
    have hnorm : ‖ψ z z0‖ ≤ 1 := (PiLp.norm_apply_le (ψ z) z0).trans (le_of_eq (hψ z))
    rw [hc]
    have hz0 : z0 = Fin.snoc (fun _ => false) false := (Fin.snoc_init_self z0).symm
    rw [hz0] at hnorm ⊢
    change ‖qexKet (q := q) (w z) _‖ ≤ 1 at hnorm
    change (qexKet (q := q) (w z) _).im = 0 ∧ _ ∈ Set.Icc 0 1
    rw [qex_coord] at hnorm ⊢
    split_ifs at hnorm ⊢
    · refine ⟨Complex.ofReal_im _, ?_⟩
      rw [Complex.ofReal_re]
      exact ⟨Real.sqrt_nonneg _, by
        simpa only [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)] using hnorm⟩
    · simp
  obtain ⟨U, hU, hspec⟩ := lemma_5_6 z0 ψ hψ ho
  refine ⟨U, ?_, ?_⟩
  · intro z
    refine ⟨(hU z).1, ?_⟩
    exact congrArg WithLp.ofLp (hU z).2
  · intro z z'
    have h := qex_squared_distance (q := q) (w z) (w z')
    have hnon : 0 ≤ finiteDisagreement (q := q) (w z) (w z') := by
      nlinarith only [h, sq_nonneg ‖ψ z - ψ z'‖]
    have he : ‖ψ z - ψ z'‖ = Real.sqrt 2 * Real.sqrt (finiteDisagreement (q := q) (w z) (w z')) := by
      rw [← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2), ← h, Real.sqrt_sq (norm_nonneg _)]
    refine (hspec z z').trans ?_
    rw [he]
    calc
      _ = 2 * (Real.sqrt 2)^2 * Real.sqrt (finiteDisagreement (q := q) (w z) (w z')) := by ring
      _ ≤ _ := by rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)] <;> ring_nf <;> exact le_rfl

end QuantumLTF.Example

namespace QuantumLTF.Example

private theorem finiteDisagreement_nonneg {n q : ℕ} (u v : EuclideanSpace ℝ (Fin n)) :
    0 ≤ finiteDisagreement (q := q) u v := by
  unfold finiteDisagreement
  exact Finset.sum_nonneg (fun x _ => by split_ifs <;> first | exact gridMass_nonneg x | rfl)

private theorem average_sqrt_le {α : Type*} [Fintype α] [Nonempty α]
    (g : α → ℝ) (hg : ∀ a, 0 ≤ g a) (ε r : ℝ) (hε : 0 ≤ ε) (hr : 0 < r)
    (havg : (∑ a, g a) / (Fintype.card α : ℝ) ≤ 64*ε / r^2) :
    (∑ a, 4 * Real.sqrt (g a)) / (Fintype.card α : ℝ) ≤ 32 * Real.sqrt ε / r := by
  let N : ℝ := Fintype.card α
  have hN : 0 < N := by
    change (0 : ℝ) < (Fintype.card α : ℝ)
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card α)
  change (∑ a, g a) / N ≤ 64*ε / r^2 at havg
  change (∑ a, 4 * Real.sqrt (g a)) / N ≤ 32 * Real.sqrt ε / r
  have hsum : (∑ a, g a) ≤ N * (64 * ε / r^2) := by
    simpa only [mul_comm N] using (div_le_iff₀ hN).mp havg
  have hc := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset α)
    (fun a => Real.sqrt (g a)) (fun _ => (1 : ℝ))
  simp only [mul_one, Real.sq_sqrt (hg _), one_pow, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul] at hc
  change (∑ a, Real.sqrt (g a)) ≤ Real.sqrt (∑ a, g a) * Real.sqrt N at hc
  have hs : Real.sqrt (N * (64 * ε / r^2)) = Real.sqrt N * (8 * Real.sqrt ε / r) := by
    rw [Real.sqrt_mul hN.le, Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 64),
      Real.sqrt_sq hr.le, show Real.sqrt 64 = 8 by rw [show (64:ℝ) = 8^2 by norm_num, Real.sqrt_sq (by norm_num)]]
  have h := hc.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hsum) (Real.sqrt_nonneg N))
  rw [hs] at h
  have he : Real.sqrt N * (8 * Real.sqrt ε / r) * Real.sqrt N = N * (8 * Real.sqrt ε / r) := by
    calc
      _ = Real.sqrt N * Real.sqrt N * (8 * Real.sqrt ε / r) := by ring
      _ = _ := by rw [Real.mul_self_sqrt hN.le]
  rw [he] at h
  rw [← Finset.mul_sum]
  apply (div_le_iff₀ hN).2
  calc
    _ ≤ 4 * (N * (8 * Real.sqrt ε / r)) := mul_le_mul_of_nonneg_left h (by norm_num)
    _ = _ := by ring

/-- Turn separation and mean grid error into a single hard family of unitary example oracles. -/
theorem finite_family_from_mean_grid_error (n d q : ℕ) (hn : 0 < n) (hd : 0 < d)
    (ε : ℝ) (hε : 0 ≤ ε)
    (w : SignString d → EuclideanSpace ℝ (Fin n))
    (hw : ∀ z, ‖w z‖ = 1)
    (havg : ((∑ z : SignString d, ∑ i : Fin d, finiteDisagreement (q := q)
        (w z) (w (Function.update z i (!(z i))))) /
      ((Fintype.card (SignString d) : ℝ) * (d : ℝ))) ≤
        64 * ε / ((n : ℝ) ^ (1/4 : ℝ))^2) :
    ∃ U : SignString d → Matrix (Qubits (n*q+1)) (Qubits (n*q+1)) ℂ,
      (∀ z, ‖w z‖ = 1 ∧ IsQEX (q := q) (w z) (U z)) ∧
      ((∑ z : SignString d, ∑ i : Fin d,
          specNorm (U z - U (Function.update z i (!(z i))))) /
        ((Fintype.card (SignString d) : ℝ) * (d : ℝ))) ≤
          32 * Real.sqrt ε / (n : ℝ) ^ (1/4 : ℝ) := by
  obtain ⟨U, hU, hdist⟩ := finite_extension_bound (q := q) w
  refine ⟨U, fun z => ⟨hw z, hU z⟩, ?_⟩
  let g (x : SignString d × Fin d) :=
    finiteDisagreement (q := q) (w x.1) (w (Function.update x.1 x.2 (!(x.1 x.2))))
  have hN : (Fintype.card (SignString d × Fin d) : ℝ) =
      (Fintype.card (SignString d) : ℝ) * (d : ℝ) := by
    simp [Fintype.card_prod, Nat.cast_mul]
  haveI : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hr : 0 < (n : ℝ) ^ (1/4 : ℝ) := Real.rpow_pos_of_pos hn' _
  have hg (x) : 0 ≤ g x := finiteDisagreement_nonneg _ _
  have havg' : (∑ a, g a) / (Fintype.card (SignString d × Fin d) : ℝ) ≤
      64 * ε / ((n : ℝ) ^ (1/4 : ℝ))^2 := by
    rw [Fintype.sum_prod_type, hN]
    exact havg
  have h := average_sqrt_le g hg ε _ hε hr havg'
  rw [Fintype.sum_prod_type, hN] at h
  refine le_trans ?_ h
  gcongr with z _ i _
  exact hdist z (Function.update z i (!(z i)))

end QuantumLTF.Example

namespace HardGridSeparation

-- The Gaussian separation argument follows the accepted continuous lower-bound proof.

noncomputable def sgnBool (b : Bool) : ℝ := if b then 1 else -1

lemma sgnBool_sq (b : Bool) : sgnBool b ^ 2 = 1 := by cases b <;> simp [sgnBool]

lemma sgnBool_mul (a b : Bool) : sgnBool a * sgnBool b = 1 - 2 * (if a ≠ b then (1 : ℝ) else 0) := by
  cases a <;> cases b <;> norm_num [sgnBool]

noncomputable def wVecFun {m : ℕ} (r : ℝ) (z : Fin m → Bool) : Fin (m + 1) → ℝ :=
  Fin.cons (Real.sqrt (1 - r ^ 2)) (fun i : Fin m => r / Real.sqrt m * sgnBool (z i))

noncomputable def wVec {m : ℕ} (r : ℝ) (z : Fin m → Bool) : EuclideanSpace ℝ (Fin (m + 1)) :=
  WithLp.toLp 2 (wVecFun r z)

lemma wVec_zero {m : ℕ} (r : ℝ) (z : Fin m → Bool) :
    wVec r z 0 = Real.sqrt (1 - r ^ 2) := rfl

lemma wVec_succ {m : ℕ} (r : ℝ) (z : Fin m → Bool) (i : Fin m) :
    wVec r z i.succ = r / Real.sqrt m * sgnBool (z i) := rfl

def dHam {m : ℕ} (z z' : Fin m → Bool) : ℕ :=
  (Finset.univ.filter (fun i : Fin m => z i ≠ z' i)).card

lemma wVec_norm {m : ℕ} (hm : 1 ≤ m) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (z : Fin m → Bool) :
    ‖wVec r z‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_succ]
  simp only [wVec_zero, wVec_succ, Real.norm_eq_abs, sq_abs]
  have h1r : 0 ≤ 1 - r ^ 2 := by nlinarith
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  rw [Real.sq_sqrt h1r]
  have h_term : ∀ i : Fin m, (r / Real.sqrt m * sgnBool (z i)) ^ 2 = r ^ 2 / m := fun i => by
    rw [mul_pow, sgnBool_sq, mul_one, div_pow, Real.sq_sqrt hm_pos.le]
  simp_rw [h_term, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hm_pos.ne']
  ring

lemma wVec_inner {m : ℕ} (hm : 1 ≤ m) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (z z' : Fin m → Bool) :
    inner ℝ (wVec r z) (wVec r z') = 1 - 2 * r ^ 2 * (dHam z z' : ℝ) / (m : ℝ) := by
  rw [PiLp.inner_apply, Fin.sum_univ_succ]
  simp only [wVec_zero, wVec_succ, RCLike.inner_apply, conj_trivial]
  have h1r : 0 ≤ 1 - r ^ 2 := by nlinarith
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  rw [Real.mul_self_sqrt h1r]
  have h_term : ∀ i : Fin m,
      (r / Real.sqrt m * sgnBool (z' i)) * (r / Real.sqrt m * sgnBool (z i)) =
        r ^ 2 / m * (1 - 2 * (if z i ≠ z' i then (1 : ℝ) else 0)) := fun i => by
    calc (r / Real.sqrt m * sgnBool (z' i)) * (r / Real.sqrt m * sgnBool (z i))
        = (r / Real.sqrt m) ^ 2 * (sgnBool (z i) * sgnBool (z' i)) := by ring
      _ = r ^ 2 / m * (1 - 2 * (if z i ≠ z' i then (1 : ℝ) else 0)) := by
          rw [div_pow, Real.sq_sqrt hm_pos.le, sgnBool_mul]
  simp_rw [h_term, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, ← Finset.mul_sum,
    Finset.sum_boole]
  unfold dHam
  field_simp [hm_pos.ne']
  ring

lemma dHam_le_of_disagree_le {m : ℕ} (hm : 1 ≤ m) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / (8 * Real.pi))
    (z z' : Fin m → Bool)
    (hdis : disagree (ltf (wVec (4 * Real.pi * ε) z) 0) (ltf (wVec (4 * Real.pi * ε) z') 0) ≤ 2 * ε) :
    (dHam z z' : ℝ) ≤ (m : ℝ) / 16 := by
  let r := 4 * Real.pi * ε
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r ≤ 1 := by
    dsimp [r]
    calc 4 * Real.pi * ε ≤ 4 * Real.pi * (1 / (8 * Real.pi)) := by gcongr
      _ = 1 / 2 := by field_simp; ring
      _ ≤ 1 := by norm_num
  have hw1 : ‖wVec r z‖ = 1 := wVec_norm hm hr0 hr1 z
  have hw2 : ‖wVec r z'‖ = 1 := wVec_norm hm hr0 hr1 z'
  have h21 := (lemma_2_1 (wVec r z) (wVec r z') hw1 hw2 0 0).2
  rw [h21] at hdis
  have harc : Real.arccos (inner ℝ (wVec r z) (wVec r z')) ≤ 2 * Real.pi * ε := by
    have := (div_le_iff₀ Real.pi_pos).mp hdis
    linarith
  have hθ0 : 0 ≤ 2 * Real.pi * ε := by positivity
  have hθpi : 2 * Real.pi * ε ≤ Real.pi := by
    calc 2 * Real.pi * ε ≤ 2 * Real.pi * (1 / (8 * Real.pi)) := by gcongr
      _ = 1 / 4 := by field_simp; ring
      _ ≤ Real.pi := by linarith [Real.pi_gt_three]
  have harc_mem : Real.arccos (inner ℝ (wVec r z) (wVec r z')) ∈ Set.Icc 0 Real.pi :=
    ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
  have hcos : Real.cos (2 * Real.pi * ε) ≤ Real.cos (Real.arccos (inner ℝ (wVec r z) (wVec r z'))) :=
    Real.strictAntiOn_cos.antitoneOn harc_mem ⟨hθ0, hθpi⟩ harc
  have hin_abs : |inner ℝ (wVec r z) (wVec r z')| ≤ 1 := by
    simpa [hw1, hw2] using abs_real_inner_le_norm (wVec r z) (wVec r z')
  rw [Real.cos_arccos (abs_le.mp hin_abs).1 (abs_le.mp hin_abs).2, wVec_inner hm hr0 hr1] at hcos
  have hcos_eq : Real.cos (2 * Real.pi * ε) = 1 - 2 * Real.sin (Real.pi * ε) ^ 2 := by
    rw [show (2 * Real.pi * ε : ℝ) = 2 * (Real.pi * ε) by ring, Real.cos_two_mul]
    linarith [Real.sin_sq_add_cos_sq (Real.pi * ε)]
  rw [hcos_eq] at hcos
  have hsin : Real.sin (Real.pi * ε) ^ 2 ≤ (Real.pi * ε) ^ 2 := by
    have h1 : |Real.sin (Real.pi * ε)| ≤ Real.pi * ε := by
      simpa [abs_of_pos (mul_pos Real.pi_pos hε0)] using Real.abs_sin_le_abs (x := Real.pi * ε)
    have h2 : |Real.sin (Real.pi * ε)| ^ 2 ≤ (Real.pi * ε) ^ 2 := by gcongr
    simpa [sq_abs] using h2
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have h_bound : 2 * r ^ 2 * (dHam z z' : ℝ) / m ≤ 2 * (Real.pi * ε) ^ 2 := by linarith
  have h_eq_r : 2 * r ^ 2 * (dHam z z' : ℝ) / m =
      2 * (16 * (Real.pi * ε) ^ 2 * ((dHam z z' : ℝ) / m)) := by
    dsimp [r]; ring
  rw [h_eq_r] at h_bound
  have hpi_eps : 0 < (Real.pi * ε) ^ 2 := sq_pos_of_pos (mul_pos Real.pi_pos hε0)
  have h_bound2 : (Real.pi * ε) ^ 2 * (16 * ((dHam z z' : ℝ) / m)) ≤ (Real.pi * ε) ^ 2 * 1 := by
    linarith
  have hdiv : 16 * ((dHam z z' : ℝ) / m) ≤ 1 := le_of_mul_le_mul_left h_bound2 hpi_eps
  have h_res : (dHam z z' : ℝ) ≤ (1 / 16 : ℝ) * m := (div_le_iff₀ hm_pos).mp (by linarith)
  linarith

theorem hard_eq {d : ℕ} (ε : ℝ) (z : SignString d) :
    hardWeight d ε z = wVec (4*Real.pi*ε) z := by
  ext i
  cases i using Fin.cases <;> rfl

theorem hard_unit {d : ℕ} (hd : 1 ≤ d) {ε : ℝ} (hε : 0 < ε)
    (hεmax : ε ≤ 1 / (8 * Real.pi)) (z : SignString d) : ‖hardWeight d ε z‖ = 1 := by
  rw [hard_eq]
  refine wVec_norm hd (by positivity) ?_ z
  calc 4 * Real.pi * ε ≤ 4 * Real.pi * (1 / (8 * Real.pi)) := by gcongr
       _ = 1 / 2 := by field_simp [Real.pi_ne_zero] <;> ring
       _ ≤ 1 := by norm_num

theorem hard_rotated_separation {d : ℕ} (hd : 1 ≤ d) {ε : ℝ} (hε : 0 < ε)
    (hεmax : ε ≤ 1 / (8 * Real.pi))
    (R : EuclideanSpace ℝ (Fin (d+1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d+1)))
    (z z' : SignString d)
    (hdis : disagree (ltf (R (hardWeight d ε z)) 0) (ltf (R (hardWeight d ε z')) 0) ≤ 2*ε) :
    (hamming z z' : ℝ) ≤ (d : ℝ)/16 := by
  have hz := hard_unit hd hε hεmax z
  have hz' := hard_unit hd hε hεmax z'
  have hRz := (R.norm_map _).trans hz
  have hRz' := (R.norm_map _).trans hz'
  rw [(lemma_2_1 _ _ hRz hRz' 0 0).2, R.inner_map_map,
    ← (lemma_2_1 _ _ hz hz' 0 0).2, hard_eq, hard_eq] at hdis
  exact dHam_le_of_disagree_le hd hε hεmax z z' hdis

theorem label_as_int {n q : ℕ} (w : EuclideanSpace ℝ (Fin n)) (x : Qubits (n*q)) :
    ltf w 0 (gridPoint x) = if decide (ltf w 0 (gridPoint x) = -1) then -1 else 1 := by
  unfold ltf sgn
  simp only [sub_zero]
  by_cases h : 0 ≤ inner ℝ w (gridPoint x)
  · simp [h, not_lt_of_ge h]
  · simp [h, lt_of_not_ge h]

end HardGridSeparation

theorem solution (n : ℕ) (hn : 2 ≤ n) (ε : ℝ)
    (hε : 0 < ε) (hεmax : ε ≤ 1 / (8 * Real.pi)) (q : ℕ) :
    ∃ (w : SignString (n-1) → EuclideanSpace ℝ (Fin n))
      (U : SignString (n-1) → Matrix (Qubits (n*q+1)) (Qubits (n*q+1)) ℂ),
      (∀ z, ‖w z‖ = 1 ∧ IsQEX (q := q) (w z) (U z)) ∧
      (∀ z z', disagree (ltf (w z) 0) (ltf (w z') 0) ≤ 2*ε →
        (hamming z z' : ℝ) ≤ ((n-1 : ℕ) : ℝ)/16) ∧
      ((∑ z : SignString (n-1), ∑ i : Fin (n-1),
          specNorm (U z - U (Function.update z i (!(z i))))) /
        ((Fintype.card (SignString (n-1)) : ℝ) * ((n-1 : ℕ) : ℝ))) ≤
          32 * Real.sqrt ε / (n : ℝ) ^ (1/4 : ℝ) := by
  cases n with
  | zero => omega
  | succ d =>
    have hd : 1 ≤ d := by omega
    obtain ⟨R, hR⟩ := haar_averaged_hard_grid d hd ε hε hεmax q
    let w (z : SignString d) := R (hardWeight d ε z)
    have hw (z : SignString d) : ‖w z‖ = 1 :=
      (R.norm_map _).trans (HardGridSeparation.hard_unit hd hε hεmax z)
    have grid_eq (u v : EuclideanSpace ℝ (Fin (d+1))) :
        finiteDisagreement (q := q) u v =
          ∑ x : Qubits ((d+1)*q), if ltf u 0 (gridPoint x) ≠ ltf v 0 (gridPoint x) then
            gridWeight x / (∑ y : Qubits ((d+1)*q), gridWeight y) else 0 := by
      unfold finiteDisagreement
      apply Finset.sum_congr rfl
      intro x _
      have hiff : (label u (q := q) x ≠ label v (q := q) x) ↔
          ltf u 0 (gridPoint x) ≠ ltf v 0 (gridPoint x) := by
        change ((decide (ltf u 0 (gridPoint x) = -1)) ≠ (decide (ltf v 0 (gridPoint x) = -1))) ↔ _
        constructor
        · intro h hp
          exact h (by rw [hp])
        · intro h hp
          apply h
          calc
            _ = (if decide (ltf u 0 (gridPoint x) = -1) then -1 else 1) :=
              HardGridSeparation.label_as_int u x
            _ = (if decide (ltf v 0 (gridPoint x) = -1) then -1 else 1) := by rw [hp]
            _ = _ := (HardGridSeparation.label_as_int v x).symm
      by_cases h : label u (q := q) x ≠ label v (q := q) x
      · simp [h, hiff.mp h, gridMass]
      · simp [h, (not_congr hiff).mp h]
    obtain ⟨U, hU, hdist⟩ :=
      finite_family_from_mean_grid_error (d+1) d q (by omega) (by omega) ε hε.le w hw
        (by simp_rw [grid_eq]; exact hR)
    exact ⟨w, U, hU, fun z z' => HardGridSeparation.hard_rotated_separation hd hε hεmax R z z', hdist⟩
