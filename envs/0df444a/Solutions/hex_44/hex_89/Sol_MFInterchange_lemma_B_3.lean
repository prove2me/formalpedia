-- Prove2me | solution 1 for MFInterchange.lemma_B_3
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @joaobasso
-- created : 2026-12-11T01:13:59.753059+00:00
-- url     : https://prove2.me/submissions/b22b44e3-c05f-4b01-b02a-052b6d46fce4
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_0b.hex_42.Thm_QAlgorithms_Papers_Independent_Extend50_P18_young_projector_partial_trace
import Theorems.hex_29.hex_dd.Thm_KWSpectrum_Estimator_eq_2_4_projections
import Definitions.hex_e3.hex_30.Def_MFInterchange_Model

open MFInterchange Matrix Finset
open QAlgorithms.Papers.Independent.Extend50.P18
namespace InterchangePort
attribute [local instance] Classical.propDecidable

/-- A saturated one-edge path is wholly determined by its endpoints. -/
private theorem paths_one {d m : ℕ} (a : Omega d m) (b : Omega d (m+1)) :
    pathCount a b = if a.val ≤ b.val then 1 else 0 := by
  classical
  change Nat.card (YoungPaths a b) = _
  by_cases h : a.val ≤ b.val
  · rw [if_pos h, Nat.card_eq_one_iff_exists]
    let v : (j : Fin 2) → Omega d (m+j.val) :=
      fun j => Fin.cases a (fun i => Fin.cases b (fun z => z.elim0) i) j
    let p : YoungPaths a b := ⟨v, rfl, rfl, fun i => by fin_cases i; exact h⟩
    refine ⟨p, fun q => ?_⟩
    apply Subtype.ext
    funext j
    fin_cases j
    · exact Subtype.ext q.property.1
    · exact Subtype.ext q.property.2.1
  · rw [if_neg h]
    letI : IsEmpty (YoungPaths a b) := ⟨fun p => h (by
      have edge := p.property.2.2 (0 : Fin 1)
      change (p.val 0).val ≤ (p.val (Fin.last 1)).val at edge
      rwa [p.property.1, p.property.2.1] at edge)⟩
    simp

private theorem perm_entries {d m : ℕ} (b : Omega d m) (σ : Equiv.Perm (Fin m))
    (x y : Fin m → Fin d) : Pi b (x ∘ σ) (y ∘ σ) = Pi b x y := by
  classical
  have h := (KWSpectrum.Estimator.eq_2_4_projections b).2.2.2.2.2.2.1 σ
  have e := congrArg (fun X : Op d m => X x (y ∘ σ)) h.eq
  change (Pi b * P d σ) x (y ∘ σ) = (P d σ * Pi b) x (y ∘ σ) at e
  have key (z : Fin m → Fin d) : x = z ∘ σ.symm ↔ z = x ∘ σ := by
    constructor
    · rintro rfl; ext; simp
    · rintro rfl; ext; simp
  have ey : (y ∘ σ) ∘ σ.symm = y := by ext; simp
  simpa only [Matrix.mul_apply, P, QAlgorithms.Schur.tensorPermutation, Matrix.of_apply, ey, key,
    mul_ite, ite_mul, mul_one, one_mul, zero_mul, mul_zero, sum_ite_eq',
    Finset.mem_univ, if_true] using e.symm

private theorem inserted_last {d m : ℕ} (i : Fin (m+1)) (a : Fin d) (x : Fin m → Fin d) :
    Fin.insertNth i a x = Fin.snoc x a ∘ ((finSuccEquiv' i).trans (finSuccEquiv' (Fin.last m)).symm) := by
  funext j
  induction j using Fin.succAboveCases i with
  | x => simp
  | p j => simp

private theorem trace_last {d m : ℕ} (i : Fin (m+1)) (b : Omega d (m+1)) :
    ptrace i (Pi b) = traceFinalQudits (k := 1) (Pi b) := by
  classical
  ext x y
  change (∑ a : Fin d, Pi b (Fin.insertNth i a x) (Fin.insertNth i a y)) =
    ∑ v : Fin 1 → Fin d, Pi b (Fin.addCases x v) (Fin.addCases y v)
  let e : (Fin 1 → Fin d) ≃ Fin d := Equiv.funUnique (Fin 1) (Fin d)
  rw [← e.symm.sum_comp]
  apply sum_congr rfl
  intro a _
  have he (z : Fin m → Fin d) : Fin.addCases (motive := fun _ : Fin (m+1) => Fin d) z (e.symm a) = Fin.snoc z a := by
    funext j
    induction j using Fin.lastCases with
    | last =>
      rw [Fin.snoc_last]
      have hj : Fin.last m = Fin.natAdd m (0:Fin 1) := Fin.ext (by simp)
      rw [hj,Fin.addCases_right]
      rfl
    | cast j =>
      rw [Fin.snoc_castSucc]
      exact Fin.addCases_left (n := 1) j
  rw [he, he, inserted_last, inserted_last]
  exact perm_entries .. 

end InterchangePort

open InterchangePort in
theorem solution (d m : ℕ) (hd : 2 ≤ d) (hm : 1 ≤ m) (i : Fin (m + 1)) (lam : Omega d (m + 1)) :
    ptrace i (Pi lam) = ∑ ν ∈ minusSet lam, ((dimV lam : ℂ) / (dimV ν : ℂ)) • Pi ν := by
  classical
  rw [trace_last, Pi, young_projector_partial_trace d m 1 (by omega) (by omega) (by decide) lam, minusSet,
    Finset.sum_filter]
  refine sum_congr rfl fun a _ => ?_
  rw [paths_one]
  by_cases he : a.val ≤ lam.val
  · simp [he, IsRemoval, dimV, mpbtSchurMultiplicity, Pi]
  · simp [he, IsRemoval]
