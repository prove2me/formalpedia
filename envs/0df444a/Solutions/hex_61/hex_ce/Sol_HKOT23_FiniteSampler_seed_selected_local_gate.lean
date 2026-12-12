-- Prove2me | solution 1 for HKOT23.FiniteSampler.seed_selected_local_gate
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-12T17:26:02.40022+00:00
-- url     : https://prove2.me/submissions/e0f919a2-f128-4a64-9947-3cad5bf5c381

import Mathlib
import Theorems.hex_44.hex_63.Thm_HKOT23_FiniteSampler_seed_pattern_flag
import Theorems.hex_e6.hex_5a.Thm_HKOT23_FiniteSampler_embedded_gate_ket_action
import Theorems.hex_a1.hex_00.Thm_QuantumLTF_Membership_Supplement_embed_physical_circuit

set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 1500000

open Matrix QAlgorithms QuantumLTF.Membership
open Thm49Primitives Thm410Router QuantumLTF.Membership.Supplement HKOT23.FiniteSampler

open Classical in
theorem solution {h q N K : ℕ} (pat : Qubits h)
    (E : Fin (h+1+h) ↪ Fin N) (f : Fin (q+1) ↪ Fin N)
    (hf : f (Fin.last q) = E ((Fin.last h).castAdd h))
    (hDisj : ∀ i : Fin q, f i.castSucc ∉ Set.range E)
    (U : Matrix (Qubits q) (Qubits q) ℂ)
    (G : Circuit gates12 (q+1)) (hSize : G.size ≤ K)
    (hG : ∀ x y, G.unitary x y =
      if x (Fin.last q) = y (Fin.last q) then
        if x (Fin.last q) then U (x ∘ Fin.castSucc) (y ∘ Fin.castSucc)
        else (1 : Matrix (Qubits q) (Qubits q) ℂ) (x ∘ Fin.castSucc) (y ∘ Fin.castSucc)
      else 0) :
    ∃ C : Circuit gates12 N, C.size ≤ K+24*(h+1) ∧
      ∀ z : Qubits N, (∀ a : Fin h, z (E (Fin.natAdd (h+1) a))=false) →
        z (f (Fin.last q))=false →
        let seed := fun j : Fin h => z (E (j.castSucc.castAdd h))
        let target : Fin q ↪ Fin N := ⟨fun i => f i.castSucc,
          fun _ _ H => Fin.castSucc_injective _ (f.injective H)⟩
        act C.unitary (ket z) =
          ∑ y : Qubits q, (if seed=pat then U y (z ∘ target)
            else (1 : Matrix (Qubits q) (Qubits q) ℂ) y (z ∘ target)) •
              ket (updateOn target z y) := by
  classical
  obtain ⟨F,hF,hFact⟩ := seed_pattern_flag h N pat E
  obtain ⟨D,hD,hDact,_⟩ := embed_physical_circuit G f
  refine ⟨F++D++F,?_,?_⟩
  · simp only [Circuit.size,List.length_append] at hF hD hSize ⊢
    omega
  intro z hz hflag seed target
  let flag := f (Fin.last q)
  let active := decide (seed=pat)
  let z₁ := if seed=pat then Function.update z flag (!z flag) else z
  have actF : act F.unitary (ket z) = ket z₁ := by
    simpa only [← hf] using hFact z hz
  have flags : z₁ flag = active := by
    by_cases H : seed=pat <;> simp [z₁,active,H,flag,hflag]
  have z₁Else (i : Fin N) (hi : i ≠ flag) : z₁ i=z i := by
    by_cases H : seed=pat <;> simp [z₁,H,Function.update_of_ne hi]
  have dstNotFlag (i : Fin q) : target i ≠ flag := by
    intro H
    have H' := congrArg Fin.val (f.injective H)
    exact i.isLt.ne (by simpa using H')
  have seedNotFlag (i : Fin h) : E (i.castSucc.castAdd h) ≠ flag := by
    intro H
    have A : flag = E ((Fin.last h).castAdd h) := hf
    have H' := congrArg Fin.val (E.injective (H.trans A))
    exact i.isLt.ne (by simpa using H')
  have ancNotFlag (i : Fin h) : E (Fin.natAdd (h+1) i) ≠ flag := by
    intro H
    have A : flag = E ((Fin.last h).castAdd h) := hf
    have H' := congrArg Fin.val (E.injective (H.trans A))
    have E' : h+1+i.val=h := H'
    omega
  have outsideF (i : Fin N) (hOut : i ∉ Set.range target) (hf' : i ≠ flag) : i ∉ Set.range f := by
    rintro ⟨j,H⟩
    revert H
    refine Fin.lastCases ?_ (fun k => ?_) j
    · exact fun H => hf' H.symm
    · exact fun H => hOut ⟨_,H⟩
  have zCore : (z₁ ∘ f) ∘ Fin.castSucc = z ∘ target := by
    funext i
    exact z₁Else _ (dstNotFlag i)
  let lift (y : Qubits q) : Qubits (q+1) := Fin.lastCases active y
  let α (y : Qubits q) : ℂ := if seed=pat then U y (z ∘ target) else (1 : Matrix (Qubits q) (Qubits q) ℂ) y (z ∘ target)
  have ctrl (x : Qubits (q+1)) :
      G.unitary x (z₁ ∘ f) = if x (Fin.last q)=active then α (x ∘ Fin.castSucc) else 0 := by
    rw [hG,show (z₁ ∘ f) (Fin.last q)=active from flags,zCore]
    by_cases H : seed=pat <;> cases Hx : x (Fin.last q) <;> simp [α,active,H,Hx]
  have liftTail (y : Qubits q) : lift y ∘ Fin.castSucc = y := by funext i; simp [lift]
  have liftLast (y : Qubits q) : lift y (Fin.last q) = active := by simp [lift]
  let w (y : Qubits q) := updateOn f z₁ (lift y)
  have actD : act D.unitary (ket z₁) = ∑ y, α y • ket (w y) := by
    rw [hDact,embedded_gate_ket_action]
    let term (x : Qubits (q+1)) := G.unitary x (z₁ ∘ f) • ket (updateOn f z₁ x)
    change (∑ x, term x) = _
    have hs : (∑ x ∈ Finset.univ.image lift, term x) = ∑ x, term x := by
      refine Finset.sum_subset (Finset.subset_univ _) ?_
      intro x _ hx
      have HC : x (Fin.last q) ≠ active := by
        intro he
        apply hx
        refine Finset.mem_image.mpr ⟨x ∘ Fin.castSucc,Finset.mem_univ _,?_⟩
        funext i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · rw [liftLast,he]
        · exact congrFun (liftTail _) j
      simp only [term,ctrl,if_neg HC,zero_smul]
    rw [← hs,Finset.sum_image (fun a _ b _ H => by
      have HH := congrArg (fun x : Qubits (q+1) => x ∘ Fin.castSucc) H
      simpa only [liftTail] using HH)]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [term,ctrl,liftLast,if_pos rfl,if_true,liftTail,w]
  have wTarget (y : Qubits q) (i : Fin q) : w y (target i)=y i := by
    change updateOn f z₁ (lift y) (f i.castSucc) = _
    rw [updateOn_apply_emb]
    exact congrFun (liftTail y) i
  have wFlag (y : Qubits q) : w y flag=active := by
    rw [show flag = f (Fin.last q) from rfl,show w y = updateOn f z₁ (lift y) from rfl,
      updateOn_apply_emb,liftLast]
  have wSeed (y : Qubits q) (i : Fin h) : w y (E (i.castSucc.castAdd h))=seed i := by
    have hs : E (i.castSucc.castAdd h) ∉ Set.range target := by
      rintro ⟨j,H⟩
      exact hDisj j ⟨_,H.symm⟩
    change updateOn f z₁ (lift y) _ = _
    rw [updateOn_apply_not_mem _ _ _ (outsideF _ hs (seedNotFlag i))]
    exact z₁Else _ (seedNotFlag i)
  have wClean (y : Qubits q) (i : Fin h) : w y (E (Fin.natAdd (h+1) i))=false := by
    have hs : E (Fin.natAdd (h+1) i) ∉ Set.range target := by
      rintro ⟨j,H⟩
      exact hDisj j ⟨_,H.symm⟩
    change updateOn f z₁ (lift y) _ = _
    rw [updateOn_apply_not_mem _ _ _ (outsideF _ hs (ancNotFlag i)),z₁Else _ (ancNotFlag i)]
    exact hz i
  have clear (y : Qubits q) : act F.unitary (ket (w y)) = ket (updateOn target z y) := by
    rw [hFact _ (wClean y)]
    change ket (if (fun j => w y (E (Fin.castAdd h j.castSucc)))=pat then
      Function.update (w y) (E ((Fin.last h).castAdd h)) (!w y (E ((Fin.last h).castAdd h)))
      else w y) = _
    rw [funext (wSeed y),← hf]
    change ket (if seed=pat then Function.update (w y) flag (!(w y flag)) else w y) = _
    apply congrArg ket
    funext i
    by_cases hi : i ∈ Set.range target
    · obtain ⟨j,rfl⟩ := hi
      rw [updateOn_apply_emb]
      by_cases H : seed=pat
      · rw [if_pos H,Function.update_of_ne (dstNotFlag j),wTarget]
      · rw [if_neg H,wTarget]
    · rw [updateOn_apply_not_mem _ _ _ hi]
      by_cases hflag' : i=flag
      · subst i
        by_cases H : seed=pat
        · rw [if_pos H,Function.update_self,wFlag]
          simp [active,H,flag,hflag]
        · rw [if_neg H,wFlag]
          simp [active,H,flag,hflag]
      · have W : w y i=z i :=
          (updateOn_apply_not_mem _ _ _ (outsideF i hi hflag')).trans (z₁Else i hflag')
        by_cases H : seed=pat
        · rw [if_pos H,Function.update_of_ne hflag',W]
        · rw [if_neg H,W]
  simp only [Circuit.unitary,List.map_append,List.reverse_append,List.prod_append]
  change act (F.unitary*(D.unitary*F.unitary)) (ket z) = _
  rw [act_mul,act_mul,actF,actD,act_sum]
  simp only [act_smul,clear,α]
