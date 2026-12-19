-- Prove2me | solution 1 for QW02.all_sizes
-- status  : ACCEPTED   (prove)
-- author  : @mprotti
-- created : 2026-12-19T16:27:01.48532+00:00
-- url     : https://prove2.me/submissions/8c045dc5-48b2-41ec-ad42-90f083230dab

import Definitions.hex_ab.hex_0d.Def_QW02_coverable
import Theorems.hex_2e.hex_75.Thm_QW02_deletion
import Theorems.hex_7c.hex_2e.Thm_QW02_obstruction

namespace QW02.Count
open QW02.PathObstruction QW02.PathBranches QW02.PathJoint
namespace PathJoint
open PathObstruction PathBranches
open scoped Matrix
noncomputable section

variable {L p : ℕ} [Fact p.Prime]

theorem put_pair (y z : Site p) : (put y)ᴴ * put z = if y = z then 1 else 0 := by
  ext a b
  by_cases eq : y = z
  · subst z
    simp [put, Matrix.mul_apply, Matrix.one_apply, eq_comm]
  · simp [put, Matrix.mul_apply, eq, Ne.symm eq]

theorem put_all : (∑ y : Site p, put y * (put y)ᴴ) = 1 := by
  ext ⟨y,a⟩ ⟨z,b⟩
  simp [Matrix.sum_apply, Matrix.mul_apply, Matrix.one_apply, put, ite_and, apply_ite (starRingEnd ℂ)]

theorem selected_bijective (h : History L) :
    Function.Bijective (selected (p := p) h) := by
  suffices inj : Function.Injective (selected (p := p) h) from
    ⟨inj, Finite.surjective_of_injective inj⟩
  rintro ⟨⟨d,u⟩,t⟩ ⟨⟨e,v⟩,s⟩ eq
  cases h with
  | none => exact eq
  | some i =>
    simp only [selected, Prod.mk.injEq] at eq
    obtain ⟨⟨rfl, he⟩, rfl⟩ := eq
    have hv : u = v := by
      funext a
      exact add_right_cancel (congrFun he a)
    rw [hv]

theorem factor_unit (h : History L) (w : Input L p) :
    star (factor h w) * factor h w = 1 := by
  cases h with
  | none => simp [factor]
  | some i =>
    rw [Complex.star_def, Complex.conj_mul']
    have hn (k : ℕ) : ‖Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (p : ℂ))‖ = 1 := by
      simp [Complex.norm_exp, Complex.div_re]
    rw [show ‖factor (some i) w‖ = 1 from hn _, Complex.ofReal_one, one_pow]

theorem extract_tp (h : History L) : TP (extract (p := p) h) := by
  unfold TP
  ext i j
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [← Fintype.sum_prod_type (fun w : Input L p =>
    star (extract h w.1 w.2 i) * extract h w.1 w.2 j)]
  let e := Equiv.ofBijective _ (selected_bijective (p := p) h)
  calc
    _ = ∑ w : Input L p, if w = i then (if w = j then (1 : ℂ) else 0) else 0 := by
      apply Fintype.sum_equiv e
      intro w
      change star (extract h w.1 w.2 i) * extract h w.1 w.2 j =
        if selected h w = i then (if selected h w = j then 1 else 0) else 0
      simp only [extract, Matrix.of_apply, Prod.mk.eta]
      split_ifs <;> simp only [factor_unit, star_zero, mul_zero, zero_mul]
    _ = _ := by rw [Fintype.sum_ite_eq', Matrix.one_apply]

theorem channel_tp (h : History L) : TP (channel (p := p) h) := by
  unfold TP
  have eq (b : Env L p) : (channel h b)ᴴ * channel h b = (extract h b)ᴴ * extract h b := by
    unfold channel
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (put _)ᴴ,
      put_pair, if_pos rfl, Matrix.one_mul]
  simp only [eq]
  exact extract_tp h
end
end PathJoint
open PathObstruction PathBranches
theorem input_dimension (L p : ℕ) [Fact p.Prime] : Fintype.card (Input L p) = p ^ (L+3) := by
  simp [Input, Env, Site, Config, ZMod.card]
  ring
end QW02.Count
open QW02.Count
open QW02.Count.PathJoint

open QW02 QW02.PathBranches QW02.PathJoint
open scoped Matrix

theorem solution (p n : ℕ) [Fact p.Prime] (hn : 4 ≤ n) :
    Fintype.card (History (n-2)) = n ∧
    Fintype.card (Input (n-2) p) = p ^ (n+1) ∧
    Fintype.card (Receiver p) = p ^ 2 ∧
    Fintype.card (Site p) = p ∧
    (∀ h : History (n-2), TP (channel (p := p) h)) ∧
    (∀ S : Set (History (n-2)), coverable p S ↔ S ≠ Set.univ) := by
  have hL : 2 ≤ n - 2 := by omega
  refine ⟨?_, ?_, ?_, ZMod.card p, channel_tp, ?_⟩
  · simp only [History, Fintype.card_option, Fintype.card_fin]
    omega
  · rw [input_dimension, show n - 2 + 3 = n + 1 by omega]
  · simp [Receiver, Site, ZMod.card, pow_two]
  · intro S
    constructor
    · rintro ok rfl
      exact obstruction p (n-2) hL ok
    · intro proper
      have missing : ∃ h, h ∉ S := by
        by_contra! present
        exact proper (Set.eq_univ_of_forall present)
      obtain ⟨lost, absent⟩ := missing
      obtain ⟨V, iso, ok⟩ := deletion p (n-2) hL lost
      exact ⟨1, fun _ => V, by simpa [TP] using iso, fun h hh =>
        ok h (fun e => absent (e ▸ hh))⟩
