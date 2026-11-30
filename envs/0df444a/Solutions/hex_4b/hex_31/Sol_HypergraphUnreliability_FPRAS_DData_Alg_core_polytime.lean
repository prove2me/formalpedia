-- Prove2me | solution 1 for HypergraphUnreliability.FPRAS.DData.Alg.core_polytime
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T19:40:10.978886+00:00
-- url     : https://prove2.me/submissions/a718828b-6f51-4321-8713-2c27042043fb

import Mathlib
import Definitions.hex_83.hex_39.Def_BuhaiPapers_Background_PolyTime_Rat
import Definitions.hex_67.hex_82.Def_BuhaiPapers_Background_PolyTime_Lists
import Definitions.hex_a2.hex_f7.Def_HypergraphUnreliability_FPRAS_DiscreteData
import Definitions.hex_c7.hex_e9.Def_HypergraphUnreliability_FPRAS_DiscreteAlg
import Definitions.hex_63.hex_0d.Def_HypergraphUnreliability_FPRAS_DiscreteMachine
import Definitions.hex_24.hex_14.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_NatLength
namespace HypergraphUnreliability.FPRAS.DData.Equiv

lemma foldl_max_spec (l : List ℕ) (a : ℕ) :
    (∀ y ∈ a :: l, y ≤ l.foldl max a) ∧ l.foldl max a ∈ a :: l := by
  induction l generalizing a with
  | nil => simp
  | cons b l ih =>
    obtain ⟨h1, h2⟩ := ih (max a b)
    simp only [List.foldl_cons]
    refine ⟨fun y hy => ?_, ?_⟩
    · rcases List.mem_cons.mp hy with rfl | hy
      · exact (le_max_left _ _).trans (h1 _ (List.mem_cons_self))
      · rcases List.mem_cons.mp hy with rfl | hy
        · exact (le_max_right _ _).trans (h1 _ (List.mem_cons_self))
        · exact h1 _ (List.mem_cons_of_mem _ hy)
    · rcases List.mem_cons.mp h2 with h | h
      · rw [h]; rcases max_choice a b with h' | h' <;> simp [h']
      · simp [h]

lemma foldl_min_spec (l : List ℕ) (a : ℕ) :
    (∀ y ∈ a :: l, l.foldl min a ≤ y) ∧ l.foldl min a ∈ a :: l := by
  induction l generalizing a with
  | nil => simp
  | cons b l ih =>
    obtain ⟨h1, h2⟩ := ih (min a b)
    simp only [List.foldl_cons]
    refine ⟨fun y hy => ?_, ?_⟩
    · rcases List.mem_cons.mp hy with rfl | hy
      · exact (h1 _ (List.mem_cons_self)).trans (min_le_left _ _)
      · rcases List.mem_cons.mp hy with rfl | hy
        · exact (h1 _ (List.mem_cons_self)).trans (min_le_right _ _)
        · exact h1 _ (List.mem_cons_of_mem _ hy)
    · rcases List.mem_cons.mp h2 with h | h
      · rw [h]; rcases min_choice a b with h' | h' <;> simp [h']
      · simp [h]

lemma head_spec (ep : List ℕ) (hne : ep ≠ []) (c : Bool) :
    head ep c ∈ ep ∧ ∀ y ∈ ep, (if c then y ≤ head ep c else head ep c ≤ y) := by
  obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil hne
  cases c
  · obtain ⟨h1, h2⟩ := foldl_min_spec l a
    simp only [head, Bool.false_eq_true, ↓reduceIte, List.headD_cons, List.foldl_cons, min_self]
    exact ⟨h2, h1⟩
  · obtain ⟨h1, h2⟩ := foldl_max_spec l a
    simp only [head, ↓reduceIte, List.headD_cons, List.foldl_cons, max_self]
    exact ⟨h2, h1⟩

end HypergraphUnreliability.FPRAS.DData.Equiv

open Turing.MultiTapeTM
open Encoding (encRat)

namespace HypergraphUnreliability.FPRAS.DData.PT

open ComputableInPolyTime

variable {α : Type} {input : α ↪ List Bool}

@[fun_prop] theorem getD_nat' {l : α → List ℕ} {i : α → ℕ}
    (hl : ComputableInPolyTime l input (encList encNat)) (hi : ComputableInPolyTime i input encNat) :
    ComputableInPolyTime (fun a => (l a).getD (i a) 0) input encNat :=
  .of_tidy (ComputableTidilyInPolyTime.listGetD_binary (encA := encNat) 0 hl.tidy hi.tidy)

theorem endpoints_pt : ComputableInPolyTime (fun p : List ℕ × List ℕ => endpoints p.1 p.2)
    (encPair (encList encNat) (encList encNat)) (encList encNat) := by
  unfold endpoints
  refine listDedup ?_
  exact mapWithInput (f := fun (p : List ℕ × List ℕ) v => p.1.getD v 0) (snd _ _) (by fun_prop)

end HypergraphUnreliability.FPRAS.DData.PT

namespace HypergraphUnreliability.FPRAS.DData.PT

open ComputableInPolyTime

variable {α : Type} {input : α ↪ List Bool}

@[fun_prop] theorem endpoints_pt' {f vs : α → List ℕ}
    (hf : ComputableInPolyTime f input (encList encNat))
    (hvs : ComputableInPolyTime vs input (encList encNat)) :
    ComputableInPolyTime (fun a => endpoints (f a) (vs a)) input (encList encNat) :=
  endpoints_pt.comp (hf.prod hvs)

theorem natMax_pt : ComputableInPolyTime (fun p : ℕ × ℕ => max p.1 p.2)
    (encPair encNat encNat) encNat := by
  have : (fun p : ℕ × ℕ => max p.1 p.2) = fun p => if p.1 ≤ p.2 then p.2 else p.1 := by
    funext p; split_ifs with h
    · exact max_eq_right h
    · exact max_eq_left (by omega)
  rw [this]; fun_prop

theorem natMin_pt : ComputableInPolyTime (fun p : ℕ × ℕ => min p.1 p.2)
    (encPair encNat encNat) encNat := by
  have : (fun p : ℕ × ℕ => min p.1 p.2) = fun p => if p.1 ≤ p.2 then p.1 else p.2 := by
    funext p; split_ifs with h
    · exact min_eq_left h
    · exact min_eq_right (by omega)
  rw [this]; fun_prop

lemma size_max_le (a b : ℕ) : (encNat (max a b)).length ≤ (encNat a).length + (encNat b).length := by
  rcases le_total a b with h | h
  · rw [max_eq_right h]; omega
  · rw [max_eq_left h]; omega

lemma size_min_le (a b : ℕ) : (encNat (min a b)).length ≤ (encNat a).length + (encNat b).length := by
  rcases le_total a b with h | h
  · rw [min_eq_left h]; omega
  · rw [min_eq_right h]; omega

theorem foldlMax_pt : ComputableInPolyTime (fun l : List ℕ => l.foldl max (l.headD 0))
    (encList encNat) encNat := by
  refine .of_tidy (ComputableTidilyInPolyTime.foldlWith_of_bounded_growth
    (par := fun l : List ℕ => l) (list := fun l => l) (init := fun l => l.headD 0)
    (step := fun _ s v => max s v) (encA := encNat) (encL := encList encNat) (encP := encList encNat)
    (by fun_prop : ComputableInPolyTime (fun l : List ℕ => l) (encList encNat) (encList encNat)).tidy
    (by fun_prop : ComputableInPolyTime (fun l : List ℕ => l) (encList encNat) (encList encNat)).tidy
    (by fun_prop : ComputableInPolyTime (fun l : List ℕ => l.headD 0) (encList encNat) encNat).tidy
    (natMax_pt.comp (g := fun p : (List ℕ × ℕ) × ℕ => (p.1.2, p.2)) (by fun_prop)).tidy (growth := fun l => (encList encNat l).length)
    (PolyBounded.of_forall_le 1 1 (fun _ => by simp)) ?_)
  intro l s v hv
  have := SizedListEncoding.length_elem_le (encA := encNat) (encL := encList encNat) l v hv
  have := size_max_le s v
  omega

theorem foldlMin_pt : ComputableInPolyTime (fun l : List ℕ => l.foldl min (l.headD 0))
    (encList encNat) encNat := by
  refine .of_tidy (ComputableTidilyInPolyTime.foldlWith_of_bounded_growth
    (par := fun l : List ℕ => l) (list := fun l => l) (init := fun l => l.headD 0)
    (step := fun _ s v => min s v) (encA := encNat) (encL := encList encNat) (encP := encList encNat)
    (by fun_prop : ComputableInPolyTime (fun l : List ℕ => l) (encList encNat) (encList encNat)).tidy
    (by fun_prop : ComputableInPolyTime (fun l : List ℕ => l) (encList encNat) (encList encNat)).tidy
    (by fun_prop : ComputableInPolyTime (fun l : List ℕ => l.headD 0) (encList encNat) encNat).tidy
    (natMin_pt.comp (g := fun p : (List ℕ × ℕ) × ℕ => (p.1.2, p.2)) (by fun_prop)).tidy (growth := fun l => (encList encNat l).length)
    (PolyBounded.of_forall_le 1 1 (fun _ => by simp)) ?_)
  intro l s v hv
  have := SizedListEncoding.length_elem_le (encA := encNat) (encL := encList encNat) l v hv
  have := size_min_le s v
  omega

@[fun_prop] theorem foldlMax_pt' {l : α → List ℕ} (hl : ComputableInPolyTime l input (encList encNat)) :
    ComputableInPolyTime (fun a => (l a).foldl max ((l a).headD 0)) input encNat :=
  foldlMax_pt.comp hl
@[fun_prop] theorem foldlMin_pt' {l : α → List ℕ} (hl : ComputableInPolyTime l input (encList encNat)) :
    ComputableInPolyTime (fun a => (l a).foldl min ((l a).headD 0)) input encNat :=
  foldlMin_pt.comp hl

@[fun_prop] theorem head_pt' {l : α → List ℕ} {c : α → Bool}
    (hl : ComputableInPolyTime l input (encList encNat)) (hc : ComputableInPolyTime c input encBool) :
    ComputableInPolyTime (fun a => head (l a) (c a)) input encNat := by
  unfold head; fun_prop

theorem contract_pt : ComputableInPolyTime (fun p : (List ℕ × List ℕ) × ℕ => contract p.1.1 p.1.2 p.2)
    (encPair (encPair (encList encNat) (encList encNat)) encNat) (encList encNat) := by
  unfold contract
  exact mapWithInput (f := fun (p : (List ℕ × List ℕ) × ℕ) v => if v ∈ p.1.2 then p.2 else v)
    (by fun_prop) (by fun_prop)

@[fun_prop] theorem contract_pt' {f ep : α → List ℕ} {h : α → ℕ}
    (hf : ComputableInPolyTime f input (encList encNat))
    (hep : ComputableInPolyTime ep input (encList encNat)) (hh : ComputableInPolyTime h input encNat) :
    ComputableInPolyTime (fun a => contract (f a) (ep a) (h a)) input (encList encNat) :=
  contract_pt.comp ((hf.prod hep).prod hh)

end HypergraphUnreliability.FPRAS.DData.PT

open Turing.MultiTapeTM
open Encoding (encRat)

namespace HypergraphUnreliability.FPRAS.DData.PT

open ComputableInPolyTime

abbrev encEv : Ev ↪ List Bool := encPair (encList encNat) (encPair encNat (encPair encBool encNat))

abbrev encSt : List ℕ × ℕ × ℕ ↪ List Bool := encPair (encList encNat) (encPair encNat encUnary)

variable {α : Type} {input : α ↪ List Bool}

theorem stepA_pt' {f vs : α → List ℕ} {a b W t k J : α → ℕ} {c : α → Bool}
    (hf : ComputableInPolyTime f input (encList encNat))
    (hvs : ComputableInPolyTime vs input (encList encNat))
    (ha : ComputableInPolyTime a input encNat) (hb : ComputableInPolyTime b input encNat)
    (hW : ComputableInPolyTime W input encNat) (ht : ComputableInPolyTime t input encUnary)
    (hk : ComputableInPolyTime k input encNat) (hJ : ComputableInPolyTime J input encNat)
    (hc : ComputableInPolyTime c input encBool) :
    ComputableInPolyTime (fun x => stepA (a x) (b x) (f x, W x, t x) (vs x, k x, c x, J x))
      input (encPair (encList encNat) (encPair encNat encUnary)) := by
  unfold stepA
  dsimp only
  fun_prop

end HypergraphUnreliability.FPRAS.DData.PT

namespace HypergraphUnreliability.FPRAS.DData.PT

open ComputableInPolyTime

lemma mem_endpoints_sub (f vs : List ℕ) (v : ℕ) (hv : v ∈ endpoints f vs) : v ∈ f ∨ v = 0 := by
  unfold endpoints at hv
  rw [List.mem_dedup, List.mem_map] at hv
  obtain ⟨u, -, rfl⟩ := hv
  rw [List.getD_eq_getElem?_getD]
  cases h : f[u]? with
  | none => right; simp
  | some w => left; simpa using List.mem_of_getElem? h

lemma head_mem_or (ep : List ℕ) (c : Bool) : head ep c ∈ ep ∨ head ep c = 0 := by
  by_cases h : ep = []
  · right; subst h; cases c <;> simp [head]
  · left; exact (Equiv.head_spec ep h c).1

lemma mem_contract (f ep : List ℕ) (h v : ℕ) (hv : v ∈ contract f ep h) : v ∈ f ∨ v = h := by
  unfold contract at hv
  rw [List.mem_map] at hv
  obtain ⟨u, hu, rfl⟩ := hv
  split_ifs <;> simp_all

lemma stepA_inv (a b : ℕ) (f0 : List ℕ) (st : List ℕ × ℕ × ℕ) (ev : Ev)
    (hlen : st.1.length = f0.length) (hval : ∀ v ∈ st.1, v ∈ f0 ∨ v = 0) :
    (stepA a b st ev).1.length = f0.length ∧ (∀ v ∈ (stepA a b st ev).1, v ∈ f0 ∨ v = 0) ∧
    (stepA a b st ev).2.1 ≤ st.2.1 * (ev.2.1 + 1) ∧ (stepA a b st ev).2.2 ≤ st.2.2 + 1 := by
  unfold stepA
  split_ifs with h1 h2
  · refine ⟨hlen, hval, ?_, le_rfl⟩
    exact Nat.mul_le_mul_left _ (Nat.le_succ _)
  · refine ⟨by simp [contract, hlen], fun v hv => ?_, ?_, Nat.le_succ _⟩
    · rcases mem_contract _ _ _ v hv with h | h
      · exact hval v h
      · rw [h]
        rcases head_mem_or (endpoints st.1 ev.1) ev.2.2.1 with h' | h'
        · rcases mem_endpoints_sub _ _ _ h' with h'' | h''
          · exact hval _ h''
          · right; exact h''
        · right; exact h'
    · exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  · exact ⟨hlen, hval, Nat.le_mul_of_pos_right _ (Nat.succ_pos _), Nat.le_succ _⟩

lemma prod_succ_le_two_pow (l : List ℕ) :
    (l.map (· + 1)).prod ≤ 2 ^ (l.map (fun k => (encNat k).length + 1)).sum := by
  induction l with
  | nil => simp
  | cons k l ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons, pow_add]
    apply Nat.mul_le_mul _ ih
    have : k < 2 ^ (encNat k).length := by
      rw [encNat_apply, Nat.size_eq_bits_len]; exact Nat.lt_size_self k
    rw [pow_succ]; omega

end HypergraphUnreliability.FPRAS.DData.PT

namespace HypergraphUnreliability.FPRAS.DData.PT

open ComputableInPolyTime

lemma sum_len_le_encList {β : Type} (enc : β ↪ List Bool) (l : List β) :
    (l.map (fun a => (enc a).length + 1)).sum ≤ (encList enc l).length := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, encList_cons, List.length_append,
      length_frame]; omega

lemma encNat_le_of_le_prod (W : ℕ) (l : List ℕ) (h : W ≤ (l.map (· + 1)).prod) :
    (encNat W).length ≤ (l.map (fun k => (encNat k).length + 1)).sum + 1 := by
  apply length_encNat_le_of_lt_two_pow
  have := h.trans (prod_succ_le_two_pow l)
  have := Nat.one_le_two_pow (n := (l.map (fun k => (encNat k).length + 1)).sum)
  rw [pow_succ]; omega

lemma length_encList_nat_le (f f0 : List ℕ) (hlen : f.length = f0.length)
    (hval : ∀ v ∈ f, v ∈ f0 ∨ v = 0) :
    (encList encNat f).length ≤ (encList encNat f0).length * (2 * (encList encNat f0).length + 1) := by
  have h1 := length_encList_le encNat f (b := (encList encNat f0).length) (fun v hv => by
    rcases hval v hv with h | h
    · exact SizedListEncoding.length_elem_le (encA := encNat) (encL := encList encNat) f0 v h
    · subst h; simp)
  have h2 : f.length ≤ (encList encNat f0).length :=
    hlen ▸ SizedListEncoding.length_le (encA := encNat) (encL := encList encNat) f0
  exact h1.trans (Nat.mul_le_mul_right _ h2)

abbrev encChainIn : ((ℕ × ℕ) × List Ev) × List ℕ ↪ List Bool :=
  encPair (encPair (encPair encNat encNat) (encList encEv)) (encList encNat)

theorem stepA_proj_pt : ComputableInPolyTime
    (fun q : ((ℕ × ℕ) × (List ℕ × ℕ × ℕ)) × Ev => stepA q.1.1.1 q.1.1.2 q.1.2 q.2)
    (encPair (encPair (encPair encNat encNat) encSt) encEv) encSt :=
  stepA_pt' (f := fun q : ((ℕ × ℕ) × (List ℕ × ℕ × ℕ)) × Ev => q.1.2.1)
    (W := fun q => q.1.2.2.1) (t := fun q => q.1.2.2.2) (vs := fun q => q.2.1)
    (k := fun q => q.2.2.1) (c := fun q => q.2.2.2.1) (J := fun q => q.2.2.2.2)
    (a := fun q => q.1.1.1) (b := fun q => q.1.1.2)
    (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
    (by fun_prop) (by fun_prop) (by fun_prop)

theorem chainA_pt : ComputableInPolyTime chainA encChainIn encSt := by
  refine .of_tidy (ComputableTidilyInPolyTime.foldlWith_spec
    (par := fun p : ((ℕ × ℕ) × List Ev) × List ℕ => p.1.1) (list := fun p => p.1.2)
    (init := fun p => (p.2, 1, 0)) (step := fun par st ev => stepA par.1 par.2 st ev)
    (encA := encEv) (encL := encList encEv) (encP := encPair encNat encNat) (encB := encSt)
    (by fun_prop : ComputableInPolyTime (fun p : ((ℕ × ℕ) × List Ev) × List ℕ => p.1.1)
      encChainIn (encPair encNat encNat)).tidy
    (by fun_prop : ComputableInPolyTime (fun p : ((ℕ × ℕ) × List Ev) × List ℕ => p.1.2)
      encChainIn (encList encEv)).tidy
    (by fun_prop : ComputableInPolyTime (fun p : ((ℕ × ℕ) × List Ev) × List ℕ =>
      ((p.2, 1, 0) : List ℕ × ℕ × ℕ)) encChainIn encSt).tidy
    stepA_proj_pt.tidy
    (fun x consumed st => st.1.length = x.2.length ∧ (∀ v ∈ st.1, v ∈ x.2 ∨ v = 0) ∧
      st.2.1 ≤ (consumed.map (fun ev => ev.2.1 + 1)).prod ∧ st.2.2 ≤ consumed.length)
    (fun x => ⟨rfl, fun v hv => Or.inl hv, by simp, by simp⟩) ?_
    (size := fun x => 16 * ((encChainIn x).length + 1) ^ 2)
    (PolyBounded.of_forall_le 16 2 (fun _ => le_rfl)) ?_).1
  · intro x consumed st value _ ⟨h1, h2, h3, h4⟩
    obtain ⟨g1, g2, g3, g4⟩ := stepA_inv x.1.1.1 x.1.1.2 x.2 st value h1 h2
    refine ⟨g1, g2, ?_, ?_⟩
    · simp only [List.map_append, List.prod_append, List.map_cons, List.map_nil, List.prod_cons,
        List.prod_nil, mul_one]
      exact g3.trans (Nat.mul_le_mul_right _ h3)
    · simp only [List.length_append, List.length_singleton]; omega
  · intro x consumed st hpre ⟨h1, h2, h3, h4⟩
    have hf := length_encList_nat_le st.1 x.2 h1 h2
    have hW : (encNat st.2.1).length ≤ (encList encEv x.1.2).length + 1 := by
      have hp := encNat_le_of_le_prod st.2.1 (consumed.map (fun ev => ev.2.1)) (by
        rw [List.map_map]; exact h3)
      refine hp.trans (Nat.add_le_add_right ?_ 1)
      rw [List.map_map]
      refine le_trans ?_ ((sum_len_le_encList encEv consumed).trans
        (length_encList_sublist encEv hpre.sublist))
      apply List.sum_le_sum
      intro ev _
      simp only [Function.comp_apply]
      have : (encNat ev.2.1).length ≤ (encEv ev).length := by
        have h1 := length_le_encPair_right (encList encNat) (encPair encNat (encPair encBool encNat)) ev
        have h2 := length_le_encPair_left encNat (encPair encBool encNat) ev.2
        exact h2.trans h1
      omega
    have ht : (encUnary st.2.2).length ≤ (encList encEv x.1.2).length := by
      have : (encUnary st.2.2).length ≤ st.2.2 := by simp
      have h5 := hpre.length_le
      have h6 := SizedListEncoding.length_le (encA := encEv) (encL := encList encEv) x.1.2
      omega
    have hx1 : (encList encEv x.1.2).length ≤ (encChainIn x).length := by
      have h1 := length_le_encPair_left (encPair (encPair encNat encNat) (encList encEv)) (encList encNat) x
      have h2 := length_le_encPair_right (encPair encNat encNat) (encList encEv) x.1
      exact h2.trans h1
    have hx2 : (encList encNat x.2).length ≤ (encChainIn x).length :=
      length_le_encPair_right (encPair (encPair encNat encNat) (encList encEv)) (encList encNat) x
    show (encPair (encList encNat) (encPair encNat encUnary) st).length ≤ _
    rw [length_encPair, length_encPair]
    set X := (encChainIn x).length
    have : (encList encNat st.1).length ≤ X * (2 * X + 1) :=
      hf.trans (Nat.mul_le_mul hx2 (by omega))
    nlinarith

end HypergraphUnreliability.FPRAS.DData.PT

namespace HypergraphUnreliability.FPRAS.DData.PT

def greedy (P : ℕ → Bool) (q : ℕ) : ℕ :=
  (List.range (q + 1)).reverse.foldl (fun k i => if k + 2 ^ i ≤ 2 ^ q ∧ P (k + 2 ^ i) then k + 2 ^ i else k) 0

lemma greedy_aux (P : ℕ → Bool) (q : ℕ) (hdown : ∀ a b, a ≤ b → P b → P a) (K : ℕ)
    (hK : ∀ k, k ≤ 2 ^ q → (P k ↔ k ≤ K)) (hKq : K ≤ 2 ^ q) :
    ∀ j, j ≤ q + 1 → ∃ k, ((List.range (q + 1)).reverse.take j).foldl
        (fun k i => if k + 2 ^ i ≤ 2 ^ q ∧ P (k + 2 ^ i) then k + 2 ^ i else k) 0 = k ∧
      k ≤ K ∧ K < k + 2 ^ (q + 1 - j) := by
  intro j hj
  induction j with
  | zero =>
    refine ⟨0, by simp, Nat.zero_le _, ?_⟩
    simp only [Nat.sub_zero, zero_add]
    calc K ≤ 2 ^ q := hKq
      _ < 2 ^ (q + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  | succ j ih =>
    obtain ⟨k, hk, hkK, hKk⟩ := ih (by omega)
    have hlen : j < ((List.range (q + 1)).reverse).length := by simp; omega
    rw [List.take_succ_eq_append_getElem hlen, List.foldl_append, hk]
    have hget : ((List.range (q + 1)).reverse)[j] = q - j := by
      simp [List.getElem_reverse]
    rw [hget]
    simp only [List.foldl_cons, List.foldl_nil]
    have hexp : q + 1 - j = (q - j) + 1 := by omega
    rw [hexp, pow_succ] at hKk
    have hexp2 : q + 1 - (j + 1) = q - j := by omega
    rw [hexp2]
    by_cases hc : k + 2 ^ (q - j) ≤ 2 ^ q ∧ P (k + 2 ^ (q - j)) = true
    · rw [if_pos hc]
      refine ⟨_, rfl, (hK _ hc.1).mp hc.2, by omega⟩
    · rw [if_neg hc]
      refine ⟨k, rfl, hkK, ?_⟩
      by_contra hcon
      push Not at hcon
      apply hc
      have h1 : k + 2 ^ (q - j) ≤ 2 ^ q := hcon.trans hKq
      exact ⟨h1, (hK _ h1).mpr hcon⟩

lemma greedy_eq (P : ℕ → Bool) (q : ℕ) (hdown : ∀ a b, a ≤ b → P b → P a) :
    greedy P q = Nat.findGreatest (fun k => P k = true) (2 ^ q) := by
  set K := Nat.findGreatest (fun k => P k = true) (2 ^ q) with hKdef
  have hKq : K ≤ 2 ^ q := Nat.findGreatest_le _
  by_cases hP0 : P 0 = true
  · have hPK : P K = true := Nat.findGreatest_spec (P := fun k => P k = true) (m := 0)
      (Nat.zero_le _) hP0
    have hK : ∀ k, k ≤ 2 ^ q → (P k = true ↔ k ≤ K) := by
      intro k hk
      exact ⟨fun h => Nat.le_findGreatest hk h, fun h => hdown _ _ h hPK⟩
    obtain ⟨k, hk, hkK, hKk⟩ := greedy_aux P q hdown K hK hKq (q + 1) le_rfl
    unfold greedy
    rw [List.take_of_length_le (by simp)] at hk
    rw [hk]
    simp only [Nat.sub_self, pow_zero] at hKk
    omega
  · have hnone : ∀ k, P k = false := by
      intro k
      by_contra h
      exact hP0 (hdown 0 k (Nat.zero_le _) (by simpa using h))
    have hK0 : K = 0 := by
      rw [hKdef, Nat.findGreatest_eq_zero_iff]
      intro k _ _; simp [hnone]
    rw [hK0]
    unfold greedy
    have : ∀ (l : List ℕ) (k : ℕ), l.foldl (fun k i => if k + 2 ^ i ≤ 2 ^ q ∧ P (k + 2 ^ i) then
        k + 2 ^ i else k) k = k := by
      intro l; induction l with
      | nil => intro k; rfl
      | cons i l ih => intro k; simp [hnone, ih]
    exact this _ 0

end HypergraphUnreliability.FPRAS.DData.PT

namespace HypergraphUnreliability.FPRAS.DData.PT

def keepA (A B L Q : ℕ) : ℕ := greedy (fun k => decide (k ^ (2 * L) * B ≤ A * 2 ^ (2 * L * Q))) Q

lemma keepA_eq (A B L Q : ℕ) :
    keepA A B L Q = Nat.findGreatest (fun k => k ^ (2 * L) * B ≤ A * 2 ^ (2 * L * Q)) (2 ^ Q) := by
  unfold keepA
  rw [greedy_eq]
  · simp only [decide_eq_true_eq]
  · intro a b hab h
    simp only [decide_eq_true_eq] at h ⊢
    exact le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hab _)) h

end HypergraphUnreliability.FPRAS.DData.PT

open Turing.MultiTapeTM
open Encoding (encRat)

namespace HypergraphUnreliability.FPRAS.DData.PT

open ComputableInPolyTime

def keepStep (par : (ℕ × ℕ) × (ℕ × ℕ)) (k i : ℕ) : ℕ :=
  if k + 2 ^ i ≤ 2 ^ par.2.2 ∧ (k + 2 ^ i) ^ par.1.2 * par.1.1 ≤ par.2.1 then k + 2 ^ i else k

abbrev encKP : (ℕ × ℕ) × (ℕ × ℕ) ↪ List Bool := encPair (encPair encNat encUnary) (encPair encNat encUnary)

variable {α : Type} {input : α ↪ List Bool}

theorem keepStep_pt' {B L2 rhs Q k i : α → ℕ}
    (hB : ComputableInPolyTime B input encNat) (hL : ComputableInPolyTime L2 input encUnary)
    (hr : ComputableInPolyTime rhs input encNat) (hQ : ComputableInPolyTime Q input encUnary)
    (hk : ComputableInPolyTime k input encNat) (hi : ComputableInPolyTime i input encUnary) :
    ComputableInPolyTime (fun x => keepStep ((B x, L2 x), (rhs x, Q x)) (k x) (i x)) input encNat := by
  unfold keepStep
  dsimp only
  fun_prop

theorem keepStep_pt : ComputableInPolyTime
    (fun p : ((((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) × ℕ) => keepStep p.1.1 p.1.2 p.2)
    (encPair (encPair encKP encNat) encUnary) encNat :=
  keepStep_pt' (B := fun p : ((((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) × ℕ) => p.1.1.1.1)
    (L2 := fun p => p.1.1.1.2) (rhs := fun p => p.1.1.2.1) (Q := fun p => p.1.1.2.2)
    (k := fun p => p.1.2) (i := fun p => p.2)
    (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)

end HypergraphUnreliability.FPRAS.DData.PT

namespace HypergraphUnreliability.FPRAS.DData.PT

open ComputableInPolyTime

def keepFold (par : (ℕ × ℕ) × (ℕ × ℕ)) : ℕ :=
  (List.range (par.2.2 + 1)).reverse.foldl (keepStep par) 0

lemma keepStep_size (par : (ℕ × ℕ) × (ℕ × ℕ)) (k i : ℕ) (hi : i ≤ par.2.2) :
    (encNat (keepStep par k i)).length ≤ (encNat k).length + (par.2.2 + 1) := by
  unfold keepStep
  split_ifs
  · apply length_encNat_le_of_lt_two_pow
    have h1 : k < 2 ^ (encNat k).length := by
      rw [encNat_apply, Nat.size_eq_bits_len]; exact Nat.lt_size_self k
    have h2 : 2 ^ i ≤ 2 ^ par.2.2 := Nat.pow_le_pow_right (by norm_num) hi
    have h3 : 2 ^ (encNat k).length ≤ 2 ^ ((encNat k).length + par.2.2) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    have h4 : 2 ^ par.2.2 ≤ 2 ^ ((encNat k).length + par.2.2) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [show (encNat k).length + (par.2.2 + 1) = ((encNat k).length + par.2.2) + 1 by omega,
      pow_succ]; omega
  · omega

theorem keepFold_pt : ComputableInPolyTime keepFold encKP encNat := by
  unfold keepFold
  refine .of_tidy (ComputableTidilyInPolyTime.foldlWith_of_bounded_growth
    (par := fun p : (ℕ × ℕ) × (ℕ × ℕ) => p) (list := fun p => (List.range (p.2.2 + 1)).reverse)
    (init := fun _ => 0) (step := keepStep) (encA := encUnary) (encL := encList encUnary)
    (encP := encKP) (encB := encNat)
    (by fun_prop : ComputableInPolyTime (fun p : (ℕ × ℕ) × (ℕ × ℕ) => p) encKP encKP).tidy
    ?_ (by fun_prop : ComputableInPolyTime (fun _ : (ℕ × ℕ) × (ℕ × ℕ) => (0 : ℕ)) encKP encNat).tidy
    keepStep_pt.tidy (growth := fun p => p.2.2 + 1) ?_ ?_)
  · have h1 : ComputableInPolyTime (fun p : (ℕ × ℕ) × (ℕ × ℕ) => p.2.2 + 1) encKP encUnary := by
      fun_prop
    exact (ComputableTidilyInPolyTime.listReverse encUnary).comp
      (ComputableTidilyInPolyTime.range.comp h1.tidy)
  · refine PolyBounded.of_forall_le 1 1 (fun p => ?_)
    have : p.2.2 ≤ (encKP p).length := by
      have h1 : ((encPair encNat encUnary) p.2).length ≤ (encKP p).length :=
        length_le_encPair_right (encPair encNat encUnary) (encPair encNat encUnary) p
      have h2 := length_le_encPair_right encNat encUnary p.2
      simp only [encUnary_apply, List.length_replicate] at h2
      omega
    rw [pow_one]; omega
  · intro p k i hi
    simp only [List.mem_reverse, List.mem_range] at hi
    exact keepStep_size p k i (by omega)

lemma keepA_eq_fold (A B L Q : ℕ) :
    keepA A B L Q = keepFold ((B, 2 * L), (A * 2 ^ (2 * L * Q), Q)) := by
  unfold keepA greedy keepFold keepStep
  simp only [decide_eq_true_eq]

end HypergraphUnreliability.FPRAS.DData.PT

open Turing.MultiTapeTM
open Encoding (encRat)

namespace HypergraphUnreliability.FPRAS.DData.Alg

open Parse PT ComputableInPolyTime

variable {α : Type} {input : α ↪ List Bool}

@[fun_prop] theorem bitsGetD_bin' {l : α → List Bool} {i : α → ℕ}
    (hl : ComputableInPolyTime l input encBits) (hi : ComputableInPolyTime i input encNat) :
    ComputableInPolyTime (fun a => (l a).getD (i a) false) input encBool :=
  .of_tidy (ComputableTidilyInPolyTime.listGetD_binary (encA := encBool) (encL := encBits) false
    hl.tidy hi.tidy)

@[fun_prop] theorem boolToNat' {b : α → Bool} (hb : ComputableInPolyTime b input encBool) :
    ComputableInPolyTime (fun a => (b a).toNat) input encNat := by
  have h : ComputableInPolyTime (fun b : Bool => b.toNat) encBool encNat := by
    have : (fun b : Bool => b.toNat) = fun b => if b then 1 else 0 := by
      funext b; cases b <;> rfl
    rw [this]; fun_prop
  exact h.comp hb

def drawStep (par : List Bool × ℕ) (v i : ℕ) : ℕ := 2 * v + (par.1.getD (par.2 + i) false).toNat

theorem drawStep_pt' {cs : α → List Bool} {pos v i : α → ℕ}
    (hcs : ComputableInPolyTime cs input encBits) (hpos : ComputableInPolyTime pos input encNat)
    (hv : ComputableInPolyTime v input encNat) (hi : ComputableInPolyTime i input encUnary) :
    ComputableInPolyTime (fun a => drawStep (cs a, pos a) (v a) (i a)) input encNat := by
  unfold drawStep
  dsimp only
  fun_prop

theorem drawStep_pt : ComputableInPolyTime
    (fun p : ((List Bool × ℕ) × ℕ) × ℕ => drawStep p.1.1 p.1.2 p.2)
    (encPair (encPair (encPair encBits encNat) encNat) encUnary) encNat :=
  drawStep_pt' (cs := fun p : ((List Bool × ℕ) × ℕ) × ℕ => p.1.1.1) (pos := fun p => p.1.1.2)
    (v := fun p => p.1.2) (i := fun p => p.2) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)

lemma drawStep_size (par : List Bool × ℕ) (v i : ℕ) :
    (encNat (drawStep par v i)).length ≤ (encNat v).length + 1 := by
  unfold drawStep
  apply length_encNat_le_of_lt_two_pow
  have h1 : v < 2 ^ (encNat v).length := by
    rw [encNat_apply, Nat.size_eq_bits_len]; exact Nat.lt_size_self v
  have h2 := Bool.toNat_le (par.1.getD (par.2 + i) false)
  rw [pow_succ]; omega

theorem draw_pt : ComputableInPolyTime (fun p : (List Bool × ℕ) × ℕ => draw p.1.1 p.1.2 p.2)
    (encPair (encPair encBits encNat) encUnary) encNat := by
  have e : (fun p : (List Bool × ℕ) × ℕ => draw p.1.1 p.1.2 p.2) =
      fun p => (List.range p.2).foldl (drawStep p.1) 0 := by
    funext p; rfl
  rw [e]
  refine .of_tidy (ComputableTidilyInPolyTime.foldlWith_of_bounded_growth
    (par := fun p : (List Bool × ℕ) × ℕ => p.1) (list := fun p => List.range p.2)
    (init := fun _ => 0) (step := drawStep) (encA := encUnary) (encL := encList encUnary)
    (encP := encPair encBits encNat) (encB := encNat)
    (by fun_prop : ComputableInPolyTime (fun p : (List Bool × ℕ) × ℕ => p.1) _
      (encPair encBits encNat)).tidy
    (by fun_prop : ComputableInPolyTime (fun p : (List Bool × ℕ) × ℕ => List.range p.2) _
      (encList encUnary)).tidy
    (by fun_prop : ComputableInPolyTime (fun _ : (List Bool × ℕ) × ℕ => (0 : ℕ)) _ encNat).tidy
    drawStep_pt.tidy (growth := fun _ => 1) (PolyBounded.of_forall_le 1 0 (fun _ => by simp)) ?_)
  intro p v i _
  exact drawStep_size p.1 v i

@[fun_prop] theorem draw_pt' {cs : α → List Bool} {pos q : α → ℕ}
    (hcs : ComputableInPolyTime cs input encBits) (hpos : ComputableInPolyTime pos input encNat)
    (hq : ComputableInPolyTime q input encUnary) :
    ComputableInPolyTime (fun a => draw (cs a) (pos a) (q a)) input encNat :=
  draw_pt.comp ((hcs.prod hpos).prod hq)

theorem evA_pt' {L m Q : α → ℕ} {E : α → List (List ℕ × ℕ)} {cs : α → List Bool} {off : α → ℕ}
    (hL : ComputableInPolyTime L input encUnary) (hm : ComputableInPolyTime m input encUnary)
    (hQ : ComputableInPolyTime Q input encUnary)
    (hE : ComputableInPolyTime E input (encList (encPair (encList encNat) encNat)))
    (hcs : ComputableInPolyTime cs input encBits) (hoff : ComputableInPolyTime off input encNat) :
    ComputableInPolyTime (fun a => (List.range (L a * (2 * m a))).map (fun k =>
      (((E a).getD (k % (2 * m a) / 2) ([], 0)).1, ((E a).getD (k % (2 * m a) / 2) ([], 0)).2,
        decide (k % 2 = 1), draw (cs a) (off a + k * Q a) (Q a)))) input (encList encEv) := by
  fun_prop

abbrev encPrm : Prm ↪ List Bool :=
  encPair (encPair encUnary (encPair encUnary (encPair encUnary encUnary)))
    (encPair (encList (encPair (encList encNat) encNat))
      (encPair encNat (encPair encNat (encPair encNat (encPair encUnary encUnary)))))

abbrev encCtx : Ctx ↪ List Bool := encPair encPrm encBits

theorem evA_pt : ComputableInPolyTime (fun p : Ctx × ℕ => evA p.1 p.2) (encPair encCtx encNat)
    (encList encEv) :=
  evA_pt' (L := fun p : Ctx × ℕ => p.1.1.1.2.2.1) (m := fun p => p.1.1.1.2.1)
    (Q := fun p => p.1.1.1.2.2.2) (E := fun p => p.1.1.2.1) (cs := fun p => p.1.2)
    (off := fun p => p.2) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
    (by fun_prop)

@[fun_prop] theorem evA_pt'' {c : α → Ctx} {off : α → ℕ}
    (hc : ComputableInPolyTime c input encCtx) (hoff : ComputableInPolyTime off input encNat) :
    ComputableInPolyTime (fun a => evA (c a) (off a)) input (encList encEv) :=
  evA_pt.comp (hc.prod hoff)

@[fun_prop] theorem chainA_pt' {p : α → ((ℕ × ℕ) × List Ev) × List ℕ}
    (hp : ComputableInPolyTime p input encChainIn) :
    ComputableInPolyTime (fun a => chainA (p a)) input encSt :=
  chainA_pt.comp hp

theorem finish_pt' {q : α → ℕ} {st : α → List ℕ × ℕ × ℕ}
    (hq : ComputableInPolyTime q input encUnary) (hst : ComputableInPolyTime st input encSt) :
    ComputableInPolyTime (fun a => finish (q a) (st a)) input encRat := by
  have e : (fun a => finish (q a) (st a)) = fun a => ((st a).2.1 : ℚ) / 2 ^ (q a * (st a).2.2) /
      ((((st a).1.dedup.length * ((st a).1.dedup.length - 1) / 2 : ℕ)) : ℚ) := by
    funext a; unfold finish; rw [Nat.choose_two_right]
  rw [e]
  have h1 : ComputableInPolyTime (fun a => (st a).1) input (encList encNat) := by fun_prop
  have h2 : ComputableInPolyTime (fun a => (st a).2.1) input encNat := by fun_prop
  have h3 : ComputableInPolyTime (fun a => (st a).2.2) input encUnary := by fun_prop
  have h4 : ComputableInPolyTime (fun a => (st a).1.dedup.length) input encUnary :=
    (length_list encNat).comp (listDedup h1)
  have h5 : ComputableInPolyTime (fun a => (st a).1.dedup.length * ((st a).1.dedup.length - 1) / 2)
      input encUnary := by
    have := unary_mul' h4 (unary_sub' h4 (by fun_prop : ComputableInPolyTime (fun _ : α => 1) input encUnary))
    exact (unary_div_const 2).comp this
  have h6 : ComputableInPolyTime (fun a => q a * (st a).2.2) input encUnary := unary_mul' hq h3
  exact rat_div' (rat_div' (rat_natCast' h2) (rat_two_pow' h6))
    (rat_natCast' ((unary_to_binary).comp h5))

theorem pairA_pt : ComputableInPolyTime (fun p : (Ctx × ℕ) × (ℕ × ℕ) => pairA p.1.1 p.2.1 p.2.2 p.1.2)
    (encPair (encPair encCtx encNat) (encPair encUnary encUnary)) encRat := by
  unfold pairA
  refine finish_pt' (q := fun p : (Ctx × ℕ) × (ℕ × ℕ) => p.1.1.1.1.2.2.2) (by fun_prop) ?_
  refine chainA_pt' ?_
  refine ComputableInPolyTime.prod (ComputableInPolyTime.prod ?_ ?_) ?_
  · exact ComputableInPolyTime.prod ((unary_to_binary).comp (by fun_prop))
      ((unary_to_binary).comp (by fun_prop))
  · exact evA_pt'' (c := fun p : (Ctx × ℕ) × (ℕ × ℕ) => p.1.1) (off := fun p => p.1.2)
      (by fun_prop) (by fun_prop)
  · have : ComputableInPolyTime (fun p : (Ctx × ℕ) × (ℕ × ℕ) => p.1.1.1.1.1)
        (encPair (encPair encCtx encNat) (encPair encUnary encUnary)) encUnary := by
      fun_prop
    have h2 : ComputableInPolyTime (fun p : (Ctx × ℕ) × (ℕ × ℕ) =>
        (List.range p.1.1.1.1.1).map (fun i => i))
        (encPair (encPair encCtx encNat) (encPair encUnary encUnary)) (encList encNat) :=
      mapWithInput (f := fun _ i => i) (ComputableInPolyTime.range.comp this)
        ((unary_to_binary).comp (snd _ _))
    simpa only [List.map_id'] using h2

theorem pairA_pt' {c : α → Ctx} {off a b : α → ℕ}
    (hc : ComputableInPolyTime c input encCtx) (hoff : ComputableInPolyTime off input encNat)
    (ha : ComputableInPolyTime a input encUnary) (hb : ComputableInPolyTime b input encUnary) :
    ComputableInPolyTime (fun x => pairA (c x) (a x) (b x) (off x)) input encRat :=
  by
    have hg : ComputableInPolyTime (fun x => ((c x, off x), (a x, b x))) input
        (encPair (encPair encCtx encNat) (encPair encUnary encUnary)) :=
      (hc.prod hoff).prod (ha.prod hb)
    have h := ComputableInPolyTime.comp pairA_pt hg
    exact h

attribute [fun_prop] pairA_pt'

theorem sampleA_gen {n CB : α → ℕ} {c : α → Ctx} {off : α → ℕ}
    (hn : ComputableInPolyTime n input encUnary) (hCB : ComputableInPolyTime CB input encNat)
    (hc : ComputableInPolyTime c input encCtx) (hoff : ComputableInPolyTime off input encNat) :
    ComputableInPolyTime (fun x => ((List.range (n x)).flatMap (fun a => (List.range (n x)).map
      (fun b => if a < b then pairA (c x) a b (off x + (a * n x + b) * CB x) else 0))).sum)
      input encRat := by
  fun_prop

theorem sampleA_pt : ComputableInPolyTime (fun p : Ctx × ℕ => sampleA p.1 p.2)
    (encPair encCtx encNat) encRat :=
  sampleA_gen (n := fun p : Ctx × ℕ => p.1.1.1.1) (CB := fun p => p.1.1.2.2.1) (c := fun p => p.1)
    (off := fun p => p.2) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)

theorem sampleA_pt' {c : α → Ctx} {off : α → ℕ}
    (hc : ComputableInPolyTime c input encCtx) (hoff : ComputableInPolyTime off input encNat) :
    ComputableInPolyTime (fun x => sampleA (c x) (off x)) input encRat := by
  have hg : ComputableInPolyTime (fun x => (c x, off x)) input (encPair encCtx encNat) :=
    hc.prod hoff
  have h := ComputableInPolyTime.comp sampleA_pt hg
  exact h

attribute [fun_prop] sampleA_pt'

end HypergraphUnreliability.FPRAS.DData.Alg

open Turing.MultiTapeTM
open Encoding (encRat)

namespace HypergraphUnreliability.FPRAS.DData.Alg

open Parse PT ComputableInPolyTime

variable {α : Type} {input : α ↪ List Bool}

theorem batchA_gen {SB S S' j : α → ℕ} {c : α → Ctx}
    (hSB : ComputableInPolyTime SB input encNat) (hS : ComputableInPolyTime S input encNat)
    (hS' : ComputableInPolyTime S' input encUnary) (hj : ComputableInPolyTime j input encUnary)
    (hc : ComputableInPolyTime c input encCtx) :
    ComputableInPolyTime (fun x => if SB x = 0 then sampleA (c x) 0 else
      ((List.range (S' x)).map (fun i => sampleA (c x) ((j x * S x + i) * SB x))).sum /
        ((S' x : ℕ) : ℚ)) input encRat := by
  have h0 : ComputableInPolyTime (fun x => decide (SB x = 0)) input encBool := by
    have : (fun x => decide (SB x = 0)) = fun x => decide (SB x ≤ 0) := by
      funext x; simp
    rw [this]; fun_prop
  have hj' : ComputableInPolyTime (fun x => j x) input encNat := (unary_to_binary).comp hj
  have hS'' : ComputableInPolyTime (fun x => S' x) input encNat := (unary_to_binary).comp hS'
  have e : (fun x => if SB x = 0 then sampleA (c x) 0 else
      ((List.range (S' x)).map (fun i => sampleA (c x) ((j x * S x + i) * SB x))).sum /
        ((S' x : ℕ) : ℚ)) = (fun x => if decide (SB x = 0) = true then sampleA (c x) 0 else
      ((List.range (S' x)).map (fun i => sampleA (c x) ((j x * S x + i) * SB x))).sum /
        ((S' x : ℕ) : ℚ)) := by
    funext x; simp only [decide_eq_true_eq]
  rw [e]
  refine ComputableInPolyTime.ite h0 ?_ ?_
  · fun_prop
  refine rat_div' (rat_sum' ?_) (rat_natCast' hS'')
  fun_prop

theorem batchA_pt : ComputableInPolyTime (fun p : Ctx × ℕ => batchA p.1 p.2)
    (encPair encCtx encUnary) encRat :=
  batchA_gen (SB := fun p : Ctx × ℕ => p.1.1.2.2.2.1) (S := fun p => p.1.1.2.2.2.2.1)
    (S' := fun p => p.1.1.2.2.2.2.2.1) (j := fun p => p.2) (c := fun p => p.1)
    (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)

theorem medianA_gen {r : α → ℕ} {c : α → Ctx}
    (hr : ComputableInPolyTime r input encUnary) (hc : ComputableInPolyTime c input encCtx) :
    ComputableInPolyTime (fun x => (((List.range (r x)).map (fun j => batchA (c x) j)).mergeSort
      (fun a b => decide (a ≤ b))).getD (r x / 2) 0) input encRat := by
  have hb : ComputableInPolyTime (fun p : α × ℕ => batchA (c p.1) p.2) (encPair input encUnary)
      encRat := by
    have hg : ComputableInPolyTime (fun p : α × ℕ => (c p.1, p.2)) (encPair input encUnary)
        (encPair encCtx encUnary) := (hc.comp (fst _ _)).prod (snd _ _)
    have h := ComputableInPolyTime.comp batchA_pt hg
    exact h
  have hl : ComputableInPolyTime (fun x => (List.range (r x)).map (fun j => batchA (c x) j)) input
      (encList encRat) := mapWithInput (f := fun x j => batchA (c x) j) (by fun_prop) hb
  have hs := listMergeSort (le := fun (_ : α) (a b : ℚ) => decide (a ≤ b)) hl
    (by
      have : ComputableInPolyTime (fun p : α × ℚ × ℚ => decide (p.2.1 ≤ p.2.2))
          (encPair input (encPair encRat encRat)) encBool := by fun_prop
      exact this)
    (fun _ a b c h1 h2 => by simp only [decide_eq_true_eq] at *; exact le_trans h1 h2)
    (fun _ a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; exact le_total a b)
  have hi : ComputableInPolyTime (fun x => r x / 2) input encUnary := (unary_div_const 2).comp hr
  exact (listGetDWithInput hs hi 0)

theorem outA_pt : ComputableInPolyTime outA encCtx encRat := by
  have h := medianA_gen (input := encCtx) (r := fun c : Ctx => c.1.2.2.2.2.2.2) (c := fun c => c)
    (by fun_prop) (by fun_prop)
  have e : outA = fun c => min 1 ((((List.range c.1.2.2.2.2.2.2).map (fun j => batchA c j)).mergeSort
      (fun a b => decide (a ≤ b))).getD (c.1.2.2.2.2.2.2 / 2) 0) := rfl
  rw [e]
  exact rat_min' (by fun_prop) h

end HypergraphUnreliability.FPRAS.DData.Alg

open Turing.MultiTapeTM
open Encoding (encRat)

namespace HypergraphUnreliability.FPRAS.DData.Alg

open Parse PT ComputableInPolyTime

variable {α : Type} {input : α ↪ List Bool}

@[fun_prop] theorem unarySum' {l : α → List ℕ} (hl : ComputableInPolyTime l input (encList encUnary)) :
    ComputableInPolyTime (fun a => (l a).sum) input encUnary := by
  have h : ComputableInPolyTime (fun a => ((l a).flatMap (fun k => List.replicate k true)).length)
      input encUnary := by
    have h1 : ComputableInPolyTime (fun a => (l a).flatMap (fun k => List.replicate k true)) input
        (encList encBool) :=
      flatMapWithInput (f := fun _ k => List.replicate k true) hl (by fun_prop)
    exact (length_list encBool).comp h1
  have e : (fun a => ((l a).flatMap (fun k => List.replicate k true)).length) =
      fun a => (l a).sum := by
    funext a; simp [List.length_flatMap]
  rwa [e] at h

@[fun_prop] theorem keepFold_pt' {B L2 rhs Q : α → ℕ}
    (hB : ComputableInPolyTime B input encNat) (hL2 : ComputableInPolyTime L2 input encUnary)
    (hrhs : ComputableInPolyTime rhs input encNat) (hQ : ComputableInPolyTime Q input encUnary) :
    ComputableInPolyTime (fun a => keepFold ((B a, L2 a), (rhs a, Q a))) input encNat := by
  have hg : ComputableInPolyTime (fun a => ((B a, L2 a), (rhs a, Q a))) input encKP :=
    (hB.prod hL2).prod (hrhs.prod hQ)
  have h := ComputableInPolyTime.comp keepFold_pt hg
  exact h

section
variable (n0 : ℕ) (es : List (List ℕ × ℕ × ℕ)) (εn εd δd B : ℕ)
def pn : ℕ := min B n0
def pβ : ℕ := (es.map (fun e => Nat.size e.2.2 + 2)).sum
def pL : ℕ := pn n0 B * pβ es + pn n0 B
def pcε : ℕ := (εd + εn - 1) / εn
def pQ : ℕ := Nat.size (64 * pL n0 es B * es.length * pcε εn εd)
def pCB : ℕ := pL n0 es B * (2 * es.length) * pQ n0 es εn εd B
def pSB : ℕ := pn n0 B * pn n0 B * pCB n0 es εn εd B
def pS : ℕ := 512 * (pn n0 B * (pn n0 B - 1) / 2) * pcε εn εd ^ 2 + 1
def pE : List (List ℕ × ℕ) := es.map (fun ed => (ed.1, keepFold ((ed.2.2, 2 * pL n0 es B),
  (ed.2.1 * 2 ^ (2 * pL n0 es B * pQ n0 es εn εd B), pQ n0 es εn εd B))))
def pr : ℕ := 2 * Nat.size δd + 1

def prmE : Prm :=
  ((pn n0 B, es.length, pL n0 es B, pQ n0 es εn εd B), pE n0 es εn εd B,
    (pCB n0 es εn εd B, pSB n0 es εn εd B, pS n0 εn εd B, min B (pS n0 εn εd B), pr δd))
end

section
variable {n0 εn εd δd B : α → ℕ} {es : α → List (List ℕ × ℕ × ℕ)}
    (hn0 : ComputableInPolyTime n0 input encNat)
    (hes : ComputableInPolyTime es input (encList (encPair (encList encNat) (encPair encNat encNat))))
    (hεn : ComputableInPolyTime εn input encNat) (hεd : ComputableInPolyTime εd input encNat)
    (hδd : ComputableInPolyTime δd input encNat) (hB : ComputableInPolyTime B input encUnary)
include hn0 hB in
theorem pn_pt : ComputableInPolyTime (fun a => pn (n0 a) (B a)) input encUnary :=
  binary_min_unary' hB hn0

include hes in
theorem pβ_pt : ComputableInPolyTime (fun a => pβ (es a)) input encUnary := by
  unfold pβ
  apply unarySum'
  exact mapWithInput (f := fun _ e => Nat.size e.2.2 + 2) hes (by fun_prop)

include hn0 hes hB in
theorem pL_pt : ComputableInPolyTime (fun a => pL (n0 a) (es a) (B a)) input encUnary := by
  unfold pL
  exact unary_add' (unary_mul' (pn_pt hn0 hB) (pβ_pt hes)) (pn_pt hn0 hB)

include hεn hεd in
theorem pcε_pt : ComputableInPolyTime (fun a => pcε (εn a) (εd a)) input encNat := by
  unfold pcε
  fun_prop

include hn0 hes hεn hεd hB in
theorem pQ_pt : ComputableInPolyTime (fun a => pQ (n0 a) (es a) (εn a) (εd a) (B a)) input
    encUnary := by
  unfold pQ
  have h1 := (unary_to_binary).comp (pL_pt hn0 hes hB)
  have h2 := (unary_to_binary).comp ((length_list _).comp hes)
  have h3 := pcε_pt hεn hεd
  have h4 : ComputableInPolyTime (fun a => 64 * pL (n0 a) (es a) (B a)) input encNat :=
    binary_mul' (by fun_prop) h1
  have h5 := binary_mul' (binary_mul' h4 h2) h3
  exact binary_size.comp h5

include hn0 hes hεn hεd hB in
theorem pCB_pt : ComputableInPolyTime (fun a => pCB (n0 a) (es a) (εn a) (εd a) (B a)) input
    encNat := by
  unfold pCB
  have hm : ComputableInPolyTime (fun a => (es a).length) input encUnary := (length_list _).comp hes
  exact (unary_to_binary).comp (unary_mul' (unary_mul' (pL_pt hn0 hes hB)
    (unary_mul' (by fun_prop) hm)) (pQ_pt hn0 hes hεn hεd hB))

include hn0 hes hεn hεd hB in
theorem pSB_pt : ComputableInPolyTime (fun a => pSB (n0 a) (es a) (εn a) (εd a) (B a)) input
    encNat := by
  unfold pSB
  have h1 := (unary_to_binary).comp (pn_pt hn0 hB)
  exact binary_mul' (binary_mul' h1 h1) (pCB_pt hn0 hes hεn hεd hB)

include hn0 hεn hεd hB in
theorem pS_pt : ComputableInPolyTime (fun a => pS (n0 a) (εn a) (εd a) (B a)) input encNat := by
  unfold pS
  have hn' := pn_pt hn0 hB
  have h1 : ComputableInPolyTime (fun a => pn (n0 a) (B a) * (pn (n0 a) (B a) - 1) / 2) input
      encUnary := (unary_div_const 2).comp (unary_mul' hn' (unary_sub' hn' (by fun_prop)))
  have h2 := (unary_to_binary).comp h1
  have h3 := pcε_pt hεn hεd
  have h4 : ComputableInPolyTime (fun a => 512 * (pn (n0 a) (B a) * (pn (n0 a) (B a) - 1) / 2))
      input encNat := binary_mul' (by fun_prop) h2
  have h5 := binary_mul' h4 (binary_mul' h3 h3)
  have e : (fun a => 512 * (pn (n0 a) (B a) * (pn (n0 a) (B a) - 1) / 2) * pcε (εn a) (εd a) ^ 2
      + 1) = fun a => 512 * (pn (n0 a) (B a) * (pn (n0 a) (B a) - 1) / 2) *
      (pcε (εn a) (εd a) * pcε (εn a) (εd a)) + 1 := by funext a; ring
  rw [e]
  fun_prop

include hn0 hes hεn hεd hB in
theorem pE_pt : ComputableInPolyTime (fun a => pE (n0 a) (es a) (εn a) (εd a) (B a)) input
    (encList (encPair (encList encNat) encNat)) := by
  unfold pE
  have hL := pL_pt hn0 hes hB
  have hQ := pQ_pt hn0 hes hεn hεd hB
  refine mapWithInput (f := fun a ed => (ed.1, keepFold ((ed.2.2, 2 * pL (n0 a) (es a) (B a)),
      (ed.2.1 * 2 ^ (2 * pL (n0 a) (es a) (B a) * pQ (n0 a) (es a) (εn a) (εd a) (B a)),
        pQ (n0 a) (es a) (εn a) (εd a) (B a))))) hes ?_
  have hL1 : ComputableInPolyTime (fun p : α × (List ℕ × ℕ × ℕ) => pL (n0 p.1) (es p.1) (B p.1))
      (encPair input (encPair (encList encNat) (encPair encNat encNat))) encUnary :=
    hL.comp (fst _ _)
  have hQ1 : ComputableInPolyTime (fun p : α × (List ℕ × ℕ × ℕ) =>
      pQ (n0 p.1) (es p.1) (εn p.1) (εd p.1) (B p.1))
      (encPair input (encPair (encList encNat) (encPair encNat encNat))) encUnary :=
    hQ.comp (fst _ _)
  have hp : ComputableInPolyTime (fun p : α × (List ℕ × ℕ × ℕ) =>
      2 ^ (2 * pL (n0 p.1) (es p.1) (B p.1) * pQ (n0 p.1) (es p.1) (εn p.1) (εd p.1) (B p.1)))
      (encPair input (encPair (encList encNat) (encPair encNat encNat))) encNat :=
    (binary_two_pow).comp (unary_mul' (unary_mul' (by fun_prop) hL1) hQ1)
  have h2 : ComputableInPolyTime (fun p : α × (List ℕ × ℕ × ℕ) => p.2.1)
      (encPair input (encPair (encList encNat) (encPair encNat encNat))) (encList encNat) := by
    fun_prop
  have h3 : ComputableInPolyTime (fun p : α × (List ℕ × ℕ × ℕ) => p.2.2.1)
      (encPair input (encPair (encList encNat) (encPair encNat encNat))) encNat := by
    fun_prop
  have h4 : ComputableInPolyTime (fun p : α × (List ℕ × ℕ × ℕ) => p.2.2.2)
      (encPair input (encPair (encList encNat) (encPair encNat encNat))) encNat := by
    fun_prop
  exact h2.prod (keepFold_pt' h4 (unary_mul' (by fun_prop) hL1) (binary_mul' h3 hp) hQ1)

include hn0 hes hεn hεd hδd hB in
theorem prmE_gen :
    ComputableInPolyTime (fun a => prmE (n0 a) (es a) (εn a) (εd a) (δd a) (B a)) input encPrm := by
  unfold prmE
  have hr : ComputableInPolyTime (fun a => pr (δd a)) input encUnary := by
    unfold pr
    have := binary_size.comp hδd
    fun_prop
  have hm : ComputableInPolyTime (fun a => (es a).length) input encUnary := (length_list _).comp hes
  exact ((pn_pt hn0 hB).prod (hm.prod ((pL_pt hn0 hes hB).prod (pQ_pt hn0 hes hεn hεd hB)))).prod
    ((pE_pt hn0 hes hεn hεd hB).prod ((pCB_pt hn0 hes hεn hεd hB).prod
      ((pSB_pt hn0 hes hεn hεd hB).prod ((pS_pt hn0 hεn hεd hB).prod
        ((binary_min_unary' hB (pS_pt hn0 hεn hεd hB)).prod hr)))))
end

end HypergraphUnreliability.FPRAS.DData.Alg

open Turing.MultiTapeTM
open Encoding (encRat)

namespace HypergraphUnreliability.FPRAS.DData.Alg

open Parse PT ComputableInPolyTime

lemma keep_eq_fold (d : RawData) (A Bd : ℕ) :
    keep d A Bd = keepFold ((Bd, 2 * L d), (A * 2 ^ (2 * L d * Q d), Q d)) := by
  rw [← keepA_eq_fold, keepA_eq]; rfl

theorem prm_eq (d : RawData) (B : ℕ) :
    prm d B = prmE d.1 d.2.1 d.2.2.1.1 d.2.2.1.2 d.2.2.2.2 B := by
  have hn : n (clip d B) = pn d.1 B := by simp [n, clip, pn, min_comm]
  have hm : m (clip d B) = d.2.1.length := rfl
  have hL : L (clip d B) = pL d.1 d.2.1 B := by
    simp only [L, hn, β, pL, pβ]; rfl
  have hcε : cε (clip d B) = pcε d.2.2.1.1 d.2.2.1.2 := rfl
  have hQ : Q (clip d B) = pQ d.1 d.2.1 d.2.2.1.1 d.2.2.1.2 B := by
    simp only [Q, hL, hm, hcε, pQ]
  have hCB : chainBits (clip d B) = pCB d.1 d.2.1 d.2.2.1.1 d.2.2.1.2 B := by
    simp only [chainBits, events, hL, hm, hQ, pCB]
  have hS : S (clip d B) = pS d.1 d.2.2.1.1 d.2.2.1.2 B := by
    simp only [S, N, hn, hcε, pS, Nat.choose_two_right]
  have hSB : sampleBits (clip d B) = pSB d.1 d.2.1 d.2.2.1.1 d.2.2.1.2 B := by
    simp only [sampleBits, hn, hCB, pSB]
  have hr : r (clip d B) = pr d.2.2.2.2 := rfl
  have hE : (clip d B).2.1.map (fun ed => (ed.1, keep (clip d B) ed.2.1 ed.2.2)) =
      pE d.1 d.2.1 d.2.2.1.1 d.2.2.1.2 B := by
    unfold pE
    apply List.map_congr_left
    intro ed _
    rw [keep_eq_fold, hL, hQ]
  unfold prm prmOf prmE
  rw [hn, hm, hL, hQ, hCB, hS, hSB, hr, hE, min_comm]

theorem prm_pt : ComputableInPolyTime (fun p : RawData × ℕ => prm p.1 p.2)
    (encPair encRawData encUnary) encPrm := by
  have e : (fun p : RawData × ℕ => prm p.1 p.2) = fun p =>
      prmE p.1.1 p.1.2.1 p.1.2.2.1.1 p.1.2.2.1.2 p.1.2.2.2.2 p.2 := by
    funext p; exact prm_eq p.1 p.2
  rw [e]
  unfold encRawData
  exact prmE_gen (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)

variable {α : Type} {input : α ↪ List Bool}

theorem natCode_pt' {x : α → ℕ} (hx : ComputableInPolyTime x input encNat) :
    ComputableInPolyTime (fun a => natCode (x a)) input encBits := by
  unfold natCode
  have hb : ComputableInPolyTime (fun a => Nat.bits (x a)) input encBits :=
    (ComputableInPolyTime.of_tidy ComputableTidilyInPolyTime.natBits).comp hx
  have hl : ComputableInPolyTime (fun a => (Nat.bits (x a)).length) input encUnary :=
    length_bits.comp hb
  have hr : ComputableInPolyTime (fun a => List.replicate (Nat.bits (x a)).length true) input
      encBits := (bitsReplicate true).comp hl
  fun_prop

theorem code_pt : ComputableInPolyTime (fun q : ℚ => fracCode (Discrete.outFrac q)) encRat
    encBits := by
  unfold fracCode Discrete.outFrac
  dsimp only
  have hnum : ComputableInPolyTime (fun q : ℚ => q.num.toNat) encRat encNat := by
    have e : (fun q : ℚ => q.num.toNat) = fun q => if decide (q.num < 0) = true then 0
        else q.num.natAbs := by
      funext q; split_ifs with h
      · simp only [decide_eq_true_eq] at h; omega
      · simp only [decide_eq_true_eq] at h; omega
    rw [e]
    have h1 : ComputableInPolyTime (fun q : ℚ => decide (q.num < 0)) encRat encBool :=
      (ComputableInPolyTime.of_tidy ComputableTidilyInPolyTime.intBin_isNeg).comp rat_num
    have h2 : ComputableInPolyTime (fun q : ℚ => q.num.natAbs) encRat encNat :=
      (ComputableInPolyTime.of_tidy ComputableTidilyInPolyTime.intBin_natAbs).comp rat_num
    exact ComputableInPolyTime.ite h1 (by fun_prop) h2
  have hden : ComputableInPolyTime (fun q : ℚ => q.den) encRat encNat := rat_den
  exact bitsAppend (natCode_pt' hnum) (natCode_pt' hden)

theorem core_pt : ComputableInPolyTime core (encPair (encPair encRawData encBits) encUnary)
    encBits := by
  have h1 : ComputableInPolyTime (fun p : (RawData × List Bool) × ℕ => prm p.1.1 p.2)
      (encPair (encPair encRawData encBits) encUnary) encPrm := by
    have hg : ComputableInPolyTime (fun p : (RawData × List Bool) × ℕ => (p.1.1, p.2))
        (encPair (encPair encRawData encBits) encUnary) (encPair encRawData encUnary) :=
      ((fst _ _).comp (fst _ _)).prod (snd _ _)
    have h := ComputableInPolyTime.comp prm_pt hg
    exact h
  have h2 : ComputableInPolyTime (fun p : (RawData × List Bool) × ℕ => (prm p.1.1 p.2, p.1.2))
      (encPair (encPair encRawData encBits) encUnary) encCtx :=
    h1.prod ((snd _ _).comp (fst _ _))
  have h3 := ComputableInPolyTime.comp outA_pt h2
  have h4 := ComputableInPolyTime.comp code_pt h3
  exact h4

end HypergraphUnreliability.FPRAS.DData.Alg

theorem solution :
    Turing.MultiTapeTM.ComputableInPolyTime HypergraphUnreliability.FPRAS.DData.Alg.core
      (Turing.MultiTapeTM.encPair
        (Turing.MultiTapeTM.encPair HypergraphUnreliability.FPRAS.Parse.encRawData Turing.MultiTapeTM.encBits)
        Turing.MultiTapeTM.encUnary) Turing.MultiTapeTM.encBits :=
  HypergraphUnreliability.FPRAS.DData.Alg.core_pt
