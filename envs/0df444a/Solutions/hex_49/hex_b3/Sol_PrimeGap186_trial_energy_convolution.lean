-- Prove2me | solution 1 for PrimeGap186.trial_energy_convolution
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T11:37:57.369883+00:00
-- url     : https://prove2.me/submissions/ba367700-9f7f-4710-8aad-90e384fac485

import Mathlib
import Definitions.hex_96.hex_42.Def_PrimeGaps186Defs
noncomputable section
namespace PrimeGap186.EnergyConv

variable {N d : ℕ}
abbrev Sig := Multiset ℕ
abbrev Row := ℕ → Sig → ℝ
def rad (x : Fin d → Fin N) := ∑ i, (x i).val
def moment (a t : Fin N → ℝ) (d r : ℕ) (s : Sig) :=
  ∑ x : Fin d → Fin N with rad x = r,
    (∏ i, a (x i)) * angularMonomial s (t ∘ x)
def init : Row := fun r s => if r = 0 then (s.map (fun _ => (0:ℝ))).prod else 0
def advance (a t : Fin N → ℝ) (m : Row) : Row := fun r s =>
  ∑ j : Fin N with j.val ≤ r, a j *
    (s.antidiagonal.map (fun p =>
      (p.1.map (fun e => t j ^ e)).prod * m (r - j.val) p.2)).sum

lemma start (a t : Fin N → ℝ) : moment a t 0 = init := by
  funext r s
  by_cases h : r = 0 <;> simp [moment, rad, angularMonomial, init, h, eq_comm]

lemma nextRow (a t : Fin N → ℝ) (d : ℕ) :
    moment a t (d+1) = advance a t (moment a t d) := by
  funext r s
  unfold moment advance
  rw [Finset.sum_filter, ← Equiv.sum_comp (Fin.consEquiv (n := d) (fun _ => Fin N)),
      Fintype.sum_prod_type, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Fin.consEquiv, Equiv.coe_fn_mk, rad, Fin.sum_univ_succ, Fin.cons_zero,
    Fin.cons_succ, Fin.prod_univ_succ, angularMonomial, Function.comp_apply]
  by_cases hj : j.val ≤ r
  · rw [if_pos hj]
    simp only [Finset.mul_sum, Multiset.sum_map_sum]
    erw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro x _
    have he : j.val + (∑ i, (x i).val) = r ↔ (∑ i, (x i).val) = r - j.val := by omega
    by_cases h : (∑ i, (x i).val) = r - j.val
    · erw [if_pos (he.mpr h), if_pos h, Multiset.prod_map_add]
      rw [← Multiset.sum_map_mul_left, ← Multiset.sum_map_mul_left]
      congr 1
      apply Multiset.map_congr rfl
      intro p _
      ring
    · erw [if_neg (mt he.mp h), if_neg h]
  · rw [if_neg hj]
    apply Finset.sum_eq_zero
    intro x _
    exact if_neg (by omega)

def table (a t : Fin N → ℝ) (d : ℕ) : Row :=
  Nat.rec (motive := fun _ => Row) init (fun _ => advance a t) d
theorem table_eq (a t : Fin N → ℝ) (d : ℕ) : table a t d = moment a t d := by
  induction d with
  | zero => exact (start a t).symm
  | succ d ih =>
    rw [nextRow, ← ih]
    rfl
end PrimeGap186.EnergyConv

end
noncomputable section
namespace PrimeGap186.EnergyConv
variable {N d : ℕ}

lemma collapse (a t : Fin N → ℝ) (s : Fin 11 → Sig) (c : Fin 11 → ℝ) (r : ℕ) :
    (∑ x : Fin d → Fin N with rad x = r, (∏ i, a (x i)) *
      (∑ b, c b * angularMonomial (s b) (t ∘ x)) ^ 2) =
    ∑ b, ∑ e, c b * c e * table a t d r (s b + s e) := by
  rw [table_eq]
  unfold moment
  simp only [Finset.mul_sum]
  conv_rhs =>
    enter [2, b]
    rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [sq, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  simp only [angularMonomial, Multiset.map_add, Multiset.prod_add]
  ring

theorem contract (N d R : ℕ) (w : ℕ → Fin N → ℝ) (P t : Fin N → ℝ)
    (K : ℕ → ℕ) (s : Fin 11 → Sig) (c : ℕ → Fin 11 → ℝ) :
    (∑ x : Fin d → Fin N with rad x ≤ R,
      (∏ i, w (K (rad x)) (x i)) *
      ((∏ i, P (x i)) * ∑ b, c (rad x) b * angularMonomial (s b) (t ∘ x)) ^ 2) =
    ∑ r ∈ Finset.range (R+1), ∑ b, ∑ e, c r b * c r e *
      table (fun j => w (K r) j * P j ^ 2) t d r (s b + s e) := by
  let S := Finset.univ.filter (fun x : Fin d → Fin N => rad x ≤ R)
  have h : ∀ x ∈ S, rad x ∈ Finset.range (R+1) :=
    fun x hx => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hx).2)
  rw [← Finset.sum_fiberwise_of_maps_to h]
  apply Finset.sum_congr rfl
  intro r hr
  rw [← collapse (d := d)]
  apply Finset.sum_congr
  · ext x
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    exact and_iff_right_of_imp fun he => he ▸ Nat.le_of_lt_succ (Finset.mem_range.mp hr)
  intro x hx
  have he : rad x = r := (Finset.mem_filter.mp hx).2
  rw [he, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow]
  ring
end PrimeGap186.EnergyConv

end

open PrimeGap186
set_option maxHeartbeats 1600000 in
theorem solution (d : ℕ) :
    let r := fun j : Fin d → Fin 98264 => ∑ i, (j i).val
    let K := fun t : ℕ => if t ≤ 89196 then 68225 else if t ≤ 95598 then 49152 else 46580
    let H := fun j : Fin d → Fin 98264 =>
      (∏ i : Fin d, (trialProfileValue (j i).val : ℝ)) *
        ∑ s : Fin 11,
          (trialRadialPolynomial s).eval₂ (Rat.castHom ℝ)
            (((r j : ℝ) + 20) * (trialMesh : ℝ) - 9 / 10) *
          angularMonomial (trialAngularSignature s) (fun i => (trialCellMidpoint (j i).val : ℝ))
    let F := fun w : ℕ → Fin 98264 → ℝ =>
      (∑ j : Fin d → Fin 98264 with r j ≤ 98263,
        (∏ i, w (K (r j)) (j i)) * (H j)^2)
    let T := fun j : Fin 98264 => (trialCellMidpoint j.val : ℝ)
    let A := fun (w : ℕ → Fin 98264 → ℝ) (k : ℕ) (j : Fin 98264) =>
      w k j * (trialProfileValue j.val : ℝ) ^ 2
    let C := fun (r : ℕ) (s : Fin 11) =>
      (trialRadialPolynomial s).eval₂ (Rat.castHom ℝ)
        (((r : ℝ) + 20) * (trialMesh : ℝ) - 9 / 10)
    let M := fun (a : Fin 98264 → ℝ) =>
      Nat.rec (motive := fun _ => ℕ → Multiset ℕ → ℝ)
        (fun r s => if r = 0 then (s.map (fun _ => (0:ℝ))).prod else 0)
        (fun _ m r s => ∑ j : Fin 98264 with j.val ≤ r, a j *
          (s.antidiagonal.map (fun p =>
            (p.1.map (fun e => T j ^ e)).prod * m (r - j.val) p.2)).sum) d
    let G := fun w : ℕ → Fin 98264 → ℝ =>
      ∑ r ∈ Finset.range 98264, ∑ b, ∑ e, C r b * C r e *
        M (A w (K r)) r (trialAngularSignature b + trialAngularSignature e)
    ∀ w, F w = G w := by
  intro r K H F T A C M G w
  have h := EnergyConv.contract 98264 d 98263 w
    (fun j => (trialProfileValue j.val : ℝ)) T K trialAngularSignature C
  unfold EnergyConv.table EnergyConv.init EnergyConv.advance EnergyConv.rad at h
  simp only [Function.comp_def] at h
  dsimp only [F, G, M, H, r, A, C, T] at *
  exact h
