-- Prove2me | solution 1 for ExactSatDP.fixed_positive_exact_sat_shift_and_DP_witnesses
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-11-30T05:34:17.010384+00:00
-- url     : https://prove2.me/submissions/74bbe37c-db49-40de-89b9-f10e7ee98dcb

import Definitions.hex_de.hex_a5.Def_B66P0802
import Mathlib.Data.Fintype.Option
import Mathlib.Tactic.Linarith
open ExactSatDP
private def pack {n t : ℕ} (b : Bool) (x : Fin n → Bool) (y : Fin t → Bool) : V n t → Bool
  | none => b
  | some (.inl i) => x i
  | some (.inr j) => y j
private theorem meaning {n t : ℕ} (F : CNF (Fin n)) (v : V n t → Bool) : sat (shift t F) v = true ↔
    (v none=true ∧ sat F (fun i => v (input i))=true ∧ ∀ j,v (opt j)=false) ∨
    (v none=false ∧ (∀ i,v (input i)=false) ∧ ∃! j,v (opt j)=true) := by
  classical
  cases sel : v none with
  | true => simp [shift,sat,List.all_append,List.all_map,List.all_flatMap,List.mem_finRange,sel,Function.comp_def,List.any_map]
  | false =>
    simp [shift,sat,List.all_append,List.all_map,List.all_flatMap,List.mem_finRange,sel,Function.comp_def,List.any_map,List.any_eq_true,List.all_eq_true]
    intro _; constructor
    · rintro ⟨⟨j,hj⟩,pair⟩; refine ⟨j,hj,?_⟩; intro l hl
      rcases lt_trichotomy l j with lt|eq|gt
      · exact False.elim (by simpa [hj,hl,not_le_of_gt lt] using pair l j)
      · exact eq
      · exact False.elim (by simpa [hj,hl,not_le_of_gt gt] using pair j l)
    · rintro ⟨j,hj,uniq⟩; refine ⟨⟨j,hj⟩,fun i l => ?_⟩
      cases H : v (opt i) with
      | false => simp
      | true => cases L : v (opt l) with
        | false => simp
        | true => exact Or.inl ((uniq l L).trans (uniq i H).symm).le
private theorem countShift {n : ℕ} (t : ℕ) (F : CNF (Fin n)) : (models (shift t F)).card=t+(models F).card := by
  classical
  let enc : (Fin t ⊕ ↥(models F)) → ↥(models (shift t F)) := fun u => match u with
    | .inl j => ⟨pack false (fun _ => false) (fun l => decide (l=j)),Finset.mem_filter.mpr ⟨Finset.mem_univ _,(meaning F _).2 (Or.inr ⟨rfl,fun _ => rfl,j,by simp [pack,opt],fun l h => by simpa [pack,opt] using h⟩)⟩⟩
    | .inr x => ⟨pack true x.val (fun _ => false),Finset.mem_filter.mpr ⟨Finset.mem_univ _,(meaning F _).2 (Or.inl ⟨rfl,(Finset.mem_filter.mp x.property).2,fun _ => rfl⟩)⟩⟩
  have bi : Function.Bijective enc := by
    constructor
    · rintro (j|x) (l|y) h
      · have e := congrArg (fun v : ↥(models (shift t F)) => v.val (opt j)) h
        have h' : j=l := by simpa [enc,pack,opt] using e.symm
        simp [h']
      · have := congrArg (fun v : ↥(models (shift t F)) => v.val none) h; simp [enc,pack] at this
      · have := congrArg (fun v : ↥(models (shift t F)) => v.val none) h; simp [enc,pack] at this
      · apply congrArg Sum.inr; apply Subtype.ext; funext i; exact congrArg (fun v : ↥(models (shift t F)) => v.val (input i)) h
    · rintro ⟨v,hv⟩; have h := (meaning F v).1 (Finset.mem_filter.mp hv).2
      rcases h with ⟨sel,satf,fixed⟩|⟨sel,fixed,j,hj,uniq⟩
      · refine ⟨Sum.inr ⟨fun i => v (input i),Finset.mem_filter.mpr ⟨Finset.mem_univ _,satf⟩⟩,Subtype.ext ?_⟩
        funext a; cases a with | none => exact sel.symm | some u => cases u with | inl i => rfl | inr l => exact (fixed l).symm
      · refine ⟨Sum.inl j,Subtype.ext ?_⟩
        funext a; cases a with
        | none => exact sel.symm
        | some u => cases u with
          | inl i => exact (fixed i).symm
          | inr l => change decide (l=j)=v (opt l); by_cases he : l=j
                     · subst l; simp [hj]
                     · cases hl : v (opt l) <;> simp_all
  simpa using (Fintype.card_congr (Equiv.ofBijective enc bi)).symm
private theorem witness {n : ℕ} (k : ℕ) (F : CNF (Fin n)) : (∃ w,verify k F w=true) ↔ k≤(models F).card := by
  classical
  have spec (w : Fin k → Fin n → Bool) : verify k F w=true ↔ (∀ i,sat F (w i)=true) ∧ Function.Injective w := by
    simp only [verify,Bool.and_eq_true,List.all_eq_true,List.mem_finRange,true_implies,Bool.or_eq_true,decide_eq_true_eq,List.any_eq_true,bne_iff_ne,true_and]
    constructor
    · rintro ⟨a,b⟩; refine ⟨a,fun i j eq => ?_⟩; rcases b i j with e|⟨z,h⟩; exact e; exact (h (congrFun eq z)).elim
    · rintro ⟨a,inj⟩; refine ⟨a,fun i j => ?_⟩; by_cases h : i=j; exact Or.inl h; right; by_contra! none; exact h (inj (funext none))
  constructor
  · rintro ⟨w,hw⟩; obtain ⟨sat',inj⟩ := (spec w).1 hw
    let f (i : Fin k) : ↥(models F) := ⟨w i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,sat' i⟩⟩
    simpa using Fintype.card_le_of_injective f (fun _ _ h => inj (congrArg Subtype.val h))
  · intro h
    let emb : Fin k ↪ ↥(models F) := (Fin.castLEEmb (show k≤Fintype.card ↥(models F) by simpa using h)).trans (Fintype.equivFin _).symm.toEmbedding
    refine ⟨fun i => (emb i).val,(spec _).2 ⟨fun i => (Finset.mem_filter.mp (emb i).property).2,fun i j e => emb.injective (Subtype.ext e)⟩⟩
private theorem sizeBound {n : ℕ} (t : ℕ) (F : CNF (Fin n)) : (shift t F).length ≤ F.length+t+n+1+t*t := by
  unfold shift; simp only [List.length_append,List.length_map,List.length_finRange,List.length_cons,List.length_nil]
  have bound (l : List (Fin t)) : (l.flatMap (fun i => ((List.finRange t).filter fun j => decide (i<j)).map (fun j => ([(none,true),(opt i,false),(opt j,false)] : List (V n t × Bool))))).length ≤ l.length*t := by
    induction l with
    | nil => simp
    | cons a l ih => have hh := List.length_filter_le (fun j => decide (a<j)) (List.finRange t); simp [Nat.add_mul] at *; omega
  have h := bound (List.finRange t); simp only [List.length_finRange] at h; omega

private theorem oldWidth {α : Type} (F : CNF α) {c} (hc : c∈F) : c.length≤literals F := by
  induction F with
  | nil => simp at hc
  | cons d F ih => rcases List.mem_cons.mp hc with rfl|h
                   · simp [literals]
                   · have := ih h; simp [literals] at *; omega
private theorem widthBound {n : ℕ} (t : ℕ) (F : CNF (Fin n)) (c) (hc : c∈shift t F) : c.length≤literals F+t+3 := by
  simp only [shift,List.mem_append,List.mem_map,List.mem_cons,List.not_mem_nil,or_false,List.mem_flatMap] at hc
  rcases hc with (((⟨d,hd,rfl⟩|⟨_,_,rfl⟩)|⟨_,_,rfl⟩)|rfl)|⟨_,_,_,_,rfl⟩
  · have h := oldWidth F hd; simp; omega
  all_goals simp <;> omega

theorem solution (n t : ℕ) (_pos : 0<t) (F : ExactSatDP.CNF (Fin n)) :
    (ExactSatDP.models (ExactSatDP.shift t F)).card=t+(ExactSatDP.models F).card ∧
    ((ExactSatDP.models (ExactSatDP.shift t F)).card=t ↔ ¬ ∃ x,ExactSatDP.sat F x=true) ∧
    ((ExactSatDP.models F).card=t ↔ (∃ w,ExactSatDP.verify t F w=true) ∧ ¬∃ w,ExactSatDP.verify (t+1) F w=true) ∧
    (ExactSatDP.shift t F).length≤F.length+t+n+1+t*t ∧
    (∀ c ∈ ExactSatDP.shift t F, c.length≤ExactSatDP.literals F+t+3) := by
  have nonempty : (models F).Nonempty ↔ ∃ x,sat F x=true := by simp [Finset.Nonempty,models]
  refine ⟨countShift t F,?_,?_,sizeBound t F,widthBound t F⟩
  · rw [countShift,←nonempty,←Finset.card_pos]; omega
  · rw [witness,witness]; omega
