-- Prove2me | solution 1 for GOSNIZK.CircuitZK.trapdoor_opened_wires
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T20:13:14.292622+00:00
-- url     : https://prove2.me/submissions/f36e3f50-d396-400e-9b24-a70078b096f6

import Mathlib
import Definitions.hex_c9.hex_0c.Def_GOSNIZK_CircuitZK_Scheme
import Definitions.hex_ba.hex_bd.Def_GOSNIZK_CircuitZK_Protocol

set_option autoImplicit false

namespace GOSTW
open scoped Classical
open GOSNIZK.CircuitZK

section
variable {α β : Type} [Fintype α] [Nonempty α]

lemma map_unif_apply (f : α → β) (b : β) :
    ((PMF.uniformOfFintype α).map f) b =
      (Nat.card {a // f a = b} : ENNReal) * (Fintype.card α : ENNReal)⁻¹ := by
  rw [PMF.map_apply, tsum_fintype]
  simp only [PMF.uniformOfFintype_apply]
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp only [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  congr 3
  ext x; simp [eq_comm]

lemma card_eq_of_map_eq {f g : α → β} (h : (PMF.uniformOfFintype α).map f = (PMF.uniformOfFintype α).map g)
    (b : β) : Nat.card {a // f a = b} = Nat.card {a // g a = b} := by
  have e := congrArg (fun μ : PMF β => μ b) h
  simp only [map_unif_apply] at e
  have hc : (Fintype.card α : ENNReal)⁻¹ ≠ 0 := by simp
  have hc' : (Fintype.card α : ENNReal)⁻¹ ≠ ⊤ := by simp
  rw [ENNReal.mul_left_inj hc hc'] at e
  exact_mod_cast e
end

/-- Product of coordinatewise equal laws. -/
lemma pi_map_eq {n : ℕ} {R C : Type} [Fintype R] [Nonempty R] (F G : Fin n → R → C)
    (h : ∀ i, (PMF.uniformOfFintype R).map (F i) = (PMF.uniformOfFintype R).map (G i)) :
    (PMF.uniformOfFintype (Fin n → R)).map (fun r i => F i (r i)) =
      (PMF.uniformOfFintype (Fin n → R)).map (fun r i => G i (r i)) := by
  ext c
  rw [map_unif_apply, map_unif_apply]
  congr 2
  have key : ∀ H : Fin n → R → C,
      Nat.card {r : Fin n → R // (fun i => H i (r i)) = c} = ∏ i, Nat.card {x // H i x = c i} := by
    intro H
    rw [← Nat.card_pi]
    apply Nat.card_congr
    refine (Equiv.subtypeEquivRight (fun r => ?_)).trans Equiv.subtypePiEquivPi
    exact funext_iff
  rw [key F, key G]
  congr 1; funext i
  exact card_eq_of_map_eq (h i) (c i)

variable {N : ℕ} {R C CK XK TK Rp Pf : Type} [AddCommGroup R] [CommGroup C]

lemma eval_pair [Fintype R] [Nonempty R] (S : Scheme N R C CK XK TK Rp Pf)
    (g : CK × TK → R → C) (ck : CK) (c : C) :
    (S.Khide.bind fun kt' => (PMF.uniformOfFintype R).map fun r => (kt'.1, g kt' r)) (ck, c) =
      ∑' kt', S.Khide kt' * (if kt'.1 = ck then ((PMF.uniformOfFintype R).map (g kt')) c else 0) := by
  rw [PMF.bind_apply]
  apply tsum_congr; intro kt'
  congr 1
  rw [PMF.map_apply, PMF.map_apply]
  split_ifs with hk
  · apply tsum_congr; intro r
    simp [Prod.ext_iff, hk]
  · simp only [Prod.ext_iff]
    apply ENNReal.tsum_eq_zero.mpr; intro r
    simp [Ne.symm hk]

lemma coord_law [Fintype R] [Nonempty R] (S : Scheme N R C CK XK TK Rp Pf)
    (hTO : S.PerfectTrapdoorOpening) (hTOI : S.PerfectTrapdoorOpeningIndist)
    (kt : CK × TK) (hkt : kt ∈ S.Khide.support) (m : ZMod N) :
    (PMF.uniformOfFintype R).map (fun r => S.com kt.1 0 r) =
      (PMF.uniformOfFintype R).map (fun r => S.com kt.1 m r) := by
  have E := congrArg (PMF.map (fun z : CK × R => (z.1, S.com z.1 m z.2))) (hTOI (fun _ => 0) (fun _ => m))
  simp only [PMF.map_bind, PMF.map_comp, Function.comp_def] at E
  ext c
  have E' := congrArg (fun μ : PMF (CK × C) => μ (kt.1, c)) E
  have L := eval_pair S (fun kt' r => S.com kt'.1 m (S.Topen kt'.2 0 r m)) kt.1 c
  have Rr := eval_pair S (fun kt' r => S.com kt'.1 m r) kt.1 c
  rw [L, Rr] at E'
  -- replace the trapdoor opened commitment on the support
  have L2 : ∀ kt' : CK × TK, S.Khide kt' * (if kt'.1 = kt.1 then
        ((PMF.uniformOfFintype R).map (fun r => S.com kt'.1 m (S.Topen kt'.2 0 r m))) c else 0) =
      S.Khide kt' * (if kt'.1 = kt.1 then ((PMF.uniformOfFintype R).map (fun r => S.com kt.1 0 r)) c else 0) := by
    intro kt'
    by_cases hs : kt' ∈ S.Khide.support
    · split_ifs with hk
      · have hf : (fun r => S.com kt'.1 m (S.Topen kt'.2 0 r m)) = (fun r => S.com kt.1 0 r) := by
          funext r; rw [hTO kt' hs 0 r m, hk]
        rw [hf]
      · rfl
    · rw [PMF.mem_support_iff, not_not] at hs
      simp [hs]
  have R2 : ∀ kt' : CK × TK, S.Khide kt' * (if kt'.1 = kt.1 then
        ((PMF.uniformOfFintype R).map (fun r => S.com kt'.1 m r)) c else 0) =
      S.Khide kt' * (if kt'.1 = kt.1 then ((PMF.uniformOfFintype R).map (fun r => S.com kt.1 m r)) c else 0) := by
    intro kt'
    split_ifs with hk
    · rw [hk]
    · rfl
  rw [tsum_congr L2, tsum_congr R2] at E'
  have fac : ∀ A : ENNReal, (∑' kt' : CK × TK, S.Khide kt' * (if kt'.1 = kt.1 then A else 0)) =
      (∑' kt' : CK × TK, if kt'.1 = kt.1 then S.Khide kt' else 0) * A := by
    intro A
    rw [← ENNReal.tsum_mul_right]
    apply tsum_congr; intro kt'
    split_ifs <;> simp
  rw [fac, fac] at E'
  have hM0 : (∑' kt' : CK × TK, if kt'.1 = kt.1 then S.Khide kt' else 0) ≠ 0 := by
    intro h0
    rw [ENNReal.tsum_eq_zero] at h0
    have := h0 kt
    simp only [if_true] at this
    exact (PMF.mem_support_iff _ _).mp hkt this
  have hMt : (∑' kt' : CK × TK, if kt'.1 = kt.1 then S.Khide kt' else 0) ≠ ⊤ := by
    apply ne_top_of_le_ne_top (PMF.tsum_coe_ne_top S.Khide)
    apply ENNReal.tsum_le_tsum; intro kt'
    split_ifs <;> simp
  exact (ENNReal.mul_right_inj hM0 hMt).mp E'

theorem main [Fintype R] [Nonempty R]
    (S : Scheme N R C CK XK TK Rp Pf) (hTO : S.PerfectTrapdoorOpening)
    (hTOI : S.PerfectTrapdoorOpeningIndist)
    (kt : CK × TK) (hkt : kt ∈ S.Khide.support) {n : ℕ} (w : Fin n → Bool) :
    (∀ (r : Fin n → R) (i : Fin n),
      S.com kt.1 (bit (w i)) (S.Topen kt.2 0 (r i) (bit (w i))) = S.com kt.1 0 (r i)) ∧
    (PMF.uniformOfFintype (Fin n → R)).map (fun r i => S.com kt.1 0 (r i)) =
      (PMF.uniformOfFintype (Fin n → R)).map (fun r i => S.com kt.1 (bit (w i)) (r i)) := by
  refine ⟨fun r i => hTO kt hkt 0 (r i) (bit (w i)), ?_⟩
  exact pi_map_eq (fun _ r => S.com kt.1 0 r) (fun i r => S.com kt.1 (bit (w i)) r)
    (fun i => coord_law S hTO hTOI kt hkt (bit (w i)))

end GOSTW

open GOSNIZK.CircuitZK in
theorem solution {N : ℕ} {R C CK XK TK Rp Pf : Type} [AddCommGroup R] [CommGroup C]
    [Fintype R] [Nonempty R]
    (S : Scheme N R C CK XK TK Rp Pf) (hTO : S.PerfectTrapdoorOpening)
    (hTOI : S.PerfectTrapdoorOpeningIndist)
    (kt : CK × TK) (hkt : kt ∈ S.Khide.support) {n : ℕ} (w : Fin n → Bool) :
    (∀ (r : Fin n → R) (i : Fin n),
      S.com kt.1 (bit (w i)) (S.Topen kt.2 0 (r i) (bit (w i))) = S.com kt.1 0 (r i)) ∧
    (PMF.uniformOfFintype (Fin n → R)).map (fun r i => S.com kt.1 0 (r i)) =
      (PMF.uniformOfFintype (Fin n → R)).map (fun r i => S.com kt.1 (bit (w i)) (r i)) :=
  GOSTW.main S hTO hTOI kt hkt w
