-- Prove2me | solution 1 for NetworkEquilibriumCLS.LinearNash.DagCheck.dagCheck_poly
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T01:50:38.506152+00:00
-- url     : https://prove2.me/submissions/f267f69b-e3a6-4629-b822-602d085187bd

import Definitions.hex_f3.hex_71.Def_NetworkEquilibriumCLS_LinearNash_DagCheck
set_option autoImplicit false
namespace P1
open NetworkEquilibriumCLS.LinearNash.DagCheck
open LinearChoresCLS.Codec
open Turing.MultiTapeTM
open Encoding (encRat)
abbrev encND : NData ↪ List Bool :=
  encPair encUnary (encPair (encList (encPair encNat (encPair encNat encRat))) (encList (encPair encNat encNat)))
attribute [local irreducible] natVal natRest ratVal ratRest listOf
@[fun_prop] theorem P1natVal_p {α : Type} {input : α ↪ List Bool} {f : α → List Bool}
    (hf : ComputableInPolyTime f input encBits) :
    ComputableInPolyTime (fun a => natVal (f a)) input encNat := (ComputableInPolyTime.of_tidy natVal_poly).comp hf
@[fun_prop] theorem P1natRest_p {α : Type} {input : α ↪ List Bool} {f : α → List Bool}
    (hf : ComputableInPolyTime f input encBits) :
    ComputableInPolyTime (fun a => natRest (f a)) input encBits := (ComputableInPolyTime.of_tidy natRest_poly).comp hf
@[fun_prop] theorem P1ratVal_p {α : Type} {input : α ↪ List Bool} {f : α → List Bool}
    (hf : ComputableInPolyTime f input encBits) :
    ComputableInPolyTime (fun a => ratVal (f a)) input encRat := ratVal_poly.comp hf
@[fun_prop] theorem P1ratRest_p {α : Type} {input : α ↪ List Bool} {f : α → List Bool}
    (hf : ComputableInPolyTime f input encBits) :
    ComputableInPolyTime (fun a => ratRest (f a)) input encBits := (ComputableInPolyTime.of_tidy ratRest_poly).comp hf
theorem edgeVal_poly : ComputableInPolyTime edgeVal encBits (encPair encNat (encPair encNat encRat)) := by
  unfold edgeVal; fun_prop
theorem edgeRest_poly : ComputableInPolyTime edgeRest encBits encBits := by
  unfold edgeRest; fun_prop
theorem plVal_poly : ComputableInPolyTime plVal encBits (encPair encNat encNat) := by
  unfold plVal; fun_prop
theorem plRest_poly : ComputableInPolyTime plRest encBits encBits := by
  unfold plRest; fun_prop
theorem natsOf_poly : ComputableTidilyInPolyTime natsOf encBits (encPair (encList encNat) encBits) :=
  listOf_poly natVal natRest natVal_poly natRest_poly natRest_le
theorem edges_poly : ComputableTidilyInPolyTime (listOf edgeVal edgeRest) encBits
    (encPair (encList (encPair encNat (encPair encNat encRat))) encBits) :=
  listOf_poly edgeVal edgeRest edgeVal_poly.tidy edgeRest_poly.tidy
    (fun w => by unfold edgeRest; exact (ratRest_le _).trans ((natRest_le _).trans (natRest_le _)))
theorem pls_poly : ComputableTidilyInPolyTime (listOf plVal plRest) encBits
    (encPair (encList (encPair encNat encNat)) encBits) :=
  listOf_poly plVal plRest plVal_poly.tidy plRest_poly.tidy
    (fun w => by unfold plRest; exact (natRest_le _).trans (natRest_le _))
theorem nparse_poly : ComputableInPolyTime nparse encBits encND := by
  unfold nparse
  have h1 := natsOf_poly
  have h2 := edges_poly.comp h1.snd'
  have h3 := pls_poly.comp h2.snd'
  exact .of_tidy (((ComputableTidilyInPolyTime.length_list _).comp h1.fst').prod (h2.fst'.prod h3.fst'))
theorem lnList_poly {A : Type} {encA : A ↪ List Bool} (f : A → List Bool)
    (hf : ComputableTidilyInPolyTime f encA encBits) :
    ComputableTidilyInPolyTime (fun l : List A => NetworkEquilibriumCLS.LinearNash.encList f l)
      (encList encA) encBits := by
  unfold NetworkEquilibriumCLS.LinearNash.encList
  exact ComputableTidilyInPolyTime.bitsAppend
    (lnNat_poly.comp (ComputableTidilyInPolyTime.unary_to_binary.comp
      (ComputableTidilyInPolyTime.length_list encA)))
    (ComputableTidilyInPolyTime.flatMapToBitsWithInput ComputableTidilyInPolyTime.id'
      (hf.comp (ComputableTidilyInPolyTime.snd _ _)))
theorem edgeEnc_poly : ComputableTidilyInPolyTime edgeEnc (encPair encNat (encPair encNat encRat)) encBits := by
  unfold edgeEnc
  exact ComputableTidilyInPolyTime.bitsAppend (ComputableTidilyInPolyTime.bitsAppend
    (lnNat_poly.comp (ComputableTidilyInPolyTime.fst _ _))
    (lnNat_poly.comp ((ComputableTidilyInPolyTime.fst _ _).comp (ComputableTidilyInPolyTime.snd _ _))))
    (lnRat_poly.comp ((ComputableTidilyInPolyTime.snd _ _).comp (ComputableTidilyInPolyTime.snd _ _)))
theorem plEnc_poly : ComputableTidilyInPolyTime plEnc (encPair encNat encNat) encBits := by
  unfold plEnc
  exact ComputableTidilyInPolyTime.bitsAppend (lnNat_poly.comp (ComputableTidilyInPolyTime.fst _ _))
    (lnNat_poly.comp (ComputableTidilyInPolyTime.snd _ _))
theorem nprint_poly : ComputableInPolyTime nprint encND encBits := by
  unfold nprint
  have hr : ComputableTidilyInPolyTime (fun d : NData => List.range d.1) encND (encList encUnary) :=
    ComputableTidilyInPolyTime.range.comp (ComputableTidilyInPolyTime.fst _ _)
  have hn : ComputableTidilyInPolyTime (fun n : ℕ => NetworkEquilibriumCLS.LinearNash.encNat n) encUnary encBits :=
    lnNat_poly.comp ComputableTidilyInPolyTime.unary_to_binary
  exact .of_tidy (ComputableTidilyInPolyTime.bitsAppend (ComputableTidilyInPolyTime.bitsAppend
    ((lnList_poly _ hn).comp hr)
    ((lnList_poly _ edgeEnc_poly).comp ((ComputableTidilyInPolyTime.fst _ _).comp (ComputableTidilyInPolyTime.snd _ _))))
    ((lnList_poly _ plEnc_poly).comp ((ComputableTidilyInPolyTime.snd _ _).comp (ComputableTidilyInPolyTime.snd _ _))))
end P1
namespace P1
open NetworkEquilibriumCLS.LinearNash.DagCheck
open LinearChoresCLS.Codec
open Turing.MultiTapeTM
open Encoding (encRat)
@[fun_prop] theorem ltNU_p {α : Type} {input : α ↪ List Bool} {l r : α → ℕ}
    (hl : ComputableInPolyTime l input encNat) (hr : ComputableInPolyTime r input encUnary) :
    ComputableInPolyTime (fun a => decide (l a < r a)) input encBool :=
  ComputableInPolyTime.binary_lt' hl ((ComputableInPolyTime.of_tidy ComputableTidilyInPolyTime.unary_to_binary).comp hr)
theorem nV_poly : ComputableInPolyTime nV encND encUnary := by unfold nV; fun_prop
theorem nE_poly : ComputableInPolyTime nE encND encUnary := by unfold nE; fun_prop
theorem nP_poly : ComputableInPolyTime nP encND encUnary := by unfold nP; fun_prop
theorem eT_poly : ComputableInPolyTime (fun p : NData × ℕ => eT p.1 p.2) (encPair encND encUnary) encNat := by
  unfold eT; fun_prop
theorem eH_poly : ComputableInPolyTime (fun p : NData × ℕ => eH p.1 p.2) (encPair encND encUnary) encNat := by
  unfold eH; fun_prop
theorem eA_poly : ComputableInPolyTime (fun p : NData × ℕ => eA p.1 p.2) (encPair encND encUnary) encRat := by
  unfold eA; fun_prop
theorem pS_poly : ComputableInPolyTime (fun p : NData × ℕ => pS p.1 p.2) (encPair encND encUnary) encNat := by
  unfold pS; fun_prop
theorem pT_poly : ComputableInPolyTime (fun p : NData × ℕ => pT p.1 p.2) (encPair encND encUnary) encNat := by
  unfold pT; fun_prop
@[fun_prop] theorem nV_p {α : Type} {input : α ↪ List Bool} {d : α → NData}
    (hd : ComputableInPolyTime d input encND) : ComputableInPolyTime (fun a => nV (d a)) input encUnary :=
  nV_poly.comp hd
@[fun_prop] theorem nE_p {α : Type} {input : α ↪ List Bool} {d : α → NData}
    (hd : ComputableInPolyTime d input encND) : ComputableInPolyTime (fun a => nE (d a)) input encUnary :=
  nE_poly.comp hd
@[fun_prop] theorem nP_p {α : Type} {input : α ↪ List Bool} {d : α → NData}
    (hd : ComputableInPolyTime d input encND) : ComputableInPolyTime (fun a => nP (d a)) input encUnary :=
  nP_poly.comp hd
@[fun_prop] theorem eT_p {α : Type} {input : α ↪ List Bool} {d : α → NData} {e : α → ℕ}
    (hd : ComputableInPolyTime d input encND) (he : ComputableInPolyTime e input encUnary) :
    ComputableInPolyTime (fun a => eT (d a) (e a)) input encNat :=
  eT_poly.comp (f := fun p : NData × ℕ => eT p.1 p.2) (g := fun a => (d a, e a)) (hd.prod he)
@[fun_prop] theorem eH_p {α : Type} {input : α ↪ List Bool} {d : α → NData} {e : α → ℕ}
    (hd : ComputableInPolyTime d input encND) (he : ComputableInPolyTime e input encUnary) :
    ComputableInPolyTime (fun a => eH (d a) (e a)) input encNat :=
  eH_poly.comp (f := fun p : NData × ℕ => eH p.1 p.2) (g := fun a => (d a, e a)) (hd.prod he)
@[fun_prop] theorem eA_p {α : Type} {input : α ↪ List Bool} {d : α → NData} {e : α → ℕ}
    (hd : ComputableInPolyTime d input encND) (he : ComputableInPolyTime e input encUnary) :
    ComputableInPolyTime (fun a => eA (d a) (e a)) input encRat :=
  eA_poly.comp (f := fun p : NData × ℕ => eA p.1 p.2) (g := fun a => (d a, e a)) (hd.prod he)
@[fun_prop] theorem pS_p {α : Type} {input : α ↪ List Bool} {d : α → NData} {e : α → ℕ}
    (hd : ComputableInPolyTime d input encND) (he : ComputableInPolyTime e input encUnary) :
    ComputableInPolyTime (fun a => pS (d a) (e a)) input encNat :=
  pS_poly.comp (f := fun p : NData × ℕ => pS p.1 p.2) (g := fun a => (d a, e a)) (hd.prod he)
@[fun_prop] theorem pT_p {α : Type} {input : α ↪ List Bool} {d : α → NData} {e : α → ℕ}
    (hd : ComputableInPolyTime d input encND) (he : ComputableInPolyTime e input encUnary) :
    ComputableInPolyTime (fun a => pT (d a) (e a)) input encNat :=
  pT_poly.comp (f := fun p : NData × ℕ => pT p.1 p.2) (g := fun a => (d a, e a)) (hd.prod he)
attribute [local irreducible] nV nE nP eT eH eA pS pT
theorem shapeE_poly : ComputableInPolyTime (fun p : NData × ℕ => decide (eT p.1 p.2 < nV p.1) && decide (eH p.1 p.2 < nV p.1))
    (encPair encND encUnary) encBool := by
  fun_prop
theorem nshape_poly : ComputableInPolyTime nshape encND encBool := by
  unfold nshape; fun_prop
end P1
namespace P1
open NetworkEquilibriumCLS.LinearNash.DagCheck
open LinearChoresCLS.Codec
open Turing.MultiTapeTM
open Encoding (encRat)
@[fun_prop] theorem eqNU_p {α : Type} {input : α ↪ List Bool} {l r : α → ℕ}
    (hl : ComputableInPolyTime l input encNat) (hr : ComputableInPolyTime r input encUnary) :
    ComputableInPolyTime (fun a => decide (l a = r a)) input encBool := by
  have hr' : ComputableInPolyTime r input encNat :=
    (ComputableInPolyTime.of_tidy ComputableTidilyInPolyTime.unary_to_binary).comp hr
  have h : (fun a => decide (l a = r a)) = fun a => decide (l a ≤ r a) && decide (r a ≤ l a) := by
    funext a; rw [← Bool.decide_and]; rw [decide_eq_decide]; omega
  rw [h]
  exact ComputableInPolyTime.bool_and' (ComputableInPolyTime.binary_le' hl hr') (ComputableInPolyTime.binary_le' hr' hl)
@[fun_prop] theorem beqNN_p {α : Type} {input : α ↪ List Bool} {l r : α → ℕ}
    (hl : ComputableInPolyTime l input encNat) (hr : ComputableInPolyTime r input encNat) :
    ComputableInPolyTime (fun a => (l a == r a)) input encBool := by
  have h : (fun a => (l a == r a)) = fun a => decide (l a ≤ r a) && decide (r a ≤ l a) := by
    funext a; rw [← Bool.decide_and, beq_eq_decide]; rw [decide_eq_decide]; omega
  rw [h]
  exact ComputableInPolyTime.bool_and' (ComputableInPolyTime.binary_le' hl hr) (ComputableInPolyTime.binary_le' hr hl)
@[fun_prop] theorem getDbin_p {α : Type} {input : α ↪ List Bool} {l : α → List ℕ} {i : α → ℕ} (d : ℕ)
    (hl : ComputableInPolyTime l input (encList encNat)) (hi : ComputableInPolyTime i input encNat) :
    ComputableInPolyTime (fun a => (l a).getD (i a) d) input encNat :=
  .of_tidy (ComputableTidilyInPolyTime.listGetD_binary d hl.tidy hi.tidy)
theorem mem_len {A : Type} (enc : A ↪ List Bool) (l : List A) (v : A) (hv : v ∈ l) :
    (enc v).length ≤ (encList enc l).length := by
  have h := length_encList_sublist enc (List.singleton_sublist.2 hv)
  simp only [encList_cons, encList_nil, List.append_nil, length_frame] at h
  omega
theorem max_poly : ComputableInPolyTime (fun p : ℕ × ℕ => max p.1 p.2) (encPair encNat encNat) encNat := by
  have h : (fun p : ℕ × ℕ => max p.1 p.2) = fun p => if p.1 ≤ p.2 then p.2 else p.1 := by
    funext p; split_ifs with h <;> simp [h, max_def]
  rw [h]; fun_prop
theorem min_poly : ComputableInPolyTime (fun p : ℕ × ℕ => min p.1 p.2) (encPair encNat encNat) encNat := by
  have h : (fun p : ℕ × ℕ => min p.1 p.2) = fun p => if p.1 ≤ p.2 then p.1 else p.2 := by
    funext p; split_ifs with h <;> simp [h, min_def]
  rw [h]; fun_prop
theorem foldMax_poly : ComputableInPolyTime (fun p : List ℕ × ℕ => p.1.foldl max p.2)
    (encPair (encList encNat) encNat) encNat := by
  refine ComputableInPolyTime.foldlWithInput_of_bounded_growth (list := fun p : List ℕ × ℕ => p.1)
    (init := fun p => p.2) (step := fun _ s v => max s v)
    (growth := fun p => (encPair (encList encNat) encNat p).length) (by fun_prop)
    ⟨by fun_prop, max_poly.comp (f := fun p : ℕ × ℕ => max p.1 p.2) (g := fun q : ((List ℕ × ℕ) × ℕ) × ℕ => (q.1.2, q.2)) (((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)).prod (ComputableInPolyTime.snd _ _)), inferInstance, inferInstance⟩
    ⟨PolyBounded.self, ?_⟩
  intro p s v hv
  rcases max_choice s v with h | h <;> rw [h]
  · omega
  · have := mem_len encNat p.1 v hv
    simp only [length_encPair] at *; omega
theorem foldMin_poly : ComputableInPolyTime (fun p : List ℕ × ℕ => p.1.foldl min p.2)
    (encPair (encList encNat) encNat) encNat := by
  refine ComputableInPolyTime.foldlWithInput_of_bounded_growth (list := fun p : List ℕ × ℕ => p.1)
    (init := fun p => p.2) (step := fun _ s v => min s v)
    (growth := fun p => (encPair (encList encNat) encNat p).length) (by fun_prop)
    ⟨by fun_prop, min_poly.comp (f := fun p : ℕ × ℕ => min p.1 p.2) (g := fun q : ((List ℕ × ℕ) × ℕ) × ℕ => (q.1.2, q.2)) (((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)).prod (ComputableInPolyTime.snd _ _)), inferInstance, inferInstance⟩
    ⟨PolyBounded.self, ?_⟩
  intro p s v hv
  rcases min_choice s v with h | h <;> rw [h]
  · omega
  · have := mem_len encNat p.1 v hv
    simp only [length_encPair] at *; omega
@[fun_prop] theorem foldMax_p {α : Type} {input : α ↪ List Bool} {l : α → List ℕ} {i : α → ℕ}
    (hl : ComputableInPolyTime l input (encList encNat)) (hi : ComputableInPolyTime i input encNat) :
    ComputableInPolyTime (fun a => (l a).foldl max (i a)) input encNat :=
  foldMax_poly.comp (f := fun p : List ℕ × ℕ => p.1.foldl max p.2) (g := fun a => (l a, i a)) (hl.prod hi)
@[fun_prop] theorem foldMin_p {α : Type} {input : α ↪ List Bool} {l : α → List ℕ} {i : α → ℕ}
    (hl : ComputableInPolyTime l input (encList encNat)) (hi : ComputableInPolyTime i input encNat) :
    ComputableInPolyTime (fun a => (l a).foldl min (i a)) input encNat :=
  foldMin_poly.comp (f := fun p : List ℕ × ℕ => p.1.foldl min p.2) (g := fun a => (l a, i a)) (hl.prod hi)
attribute [local irreducible] nV nE nP eT eH eA pS pT
theorem rankStep_poly : ComputableInPolyTime (fun p : NData × List ℕ => rankStep p.1 p.2)
    (encPair encND (encList encNat)) (encList encNat) := by
  unfold rankStep; fun_prop
theorem encNat_len_le (n : ℕ) : (encNat n).length ≤ n := by
  rw [encNat_apply, Nat.size_eq_bits_len]
  exact Nat.size_le.mpr Nat.lt_two_pow_self
theorem foldl_max_le (l : List ℕ) (init B : ℕ) (h0 : init ≤ B) (h : ∀ x ∈ l, x ≤ B) :
    l.foldl max init ≤ B := by
  induction l generalizing init with
  | nil => simpa
  | cons a l ih =>
    simp only [List.foldl_cons]
    exact ih _ (max_le h0 (h a (by simp))) (fun x hx => h x (by simp [hx]))
theorem getD_le (r : List ℕ) (j B : ℕ) (h : ∀ a ∈ r, a ≤ B) : r.getD j 0 ≤ B := by
  rw [List.getD_eq_getElem?_getD]
  cases hj : r[j]? with
  | none => simp
  | some v => simpa using h v (List.mem_of_getElem? hj)
theorem rankStep_inv (d : NData) (r : List ℕ) (i : ℕ) (h : ∀ a ∈ r, a ≤ i) :
    (rankStep d r).length = nV d ∧ ∀ a ∈ rankStep d r, a ≤ i + 1 := by
  refine ⟨by simp [rankStep], ?_⟩
  intro a ha
  simp only [rankStep, List.mem_map, List.mem_range] at ha
  obtain ⟨v, -, rfl⟩ := ha
  apply foldl_max_le
  · exact (getD_le r v i h).trans (Nat.le_succ _)
  · intro x hx
    simp only [List.mem_map, List.mem_range] at hx
    obtain ⟨e, -, rfl⟩ := hx
    split_ifs
    · exact Nat.succ_le_succ (getD_le r _ i h)
    · exact Nat.zero_le _
theorem encList_bound (st : List ℕ) (n B : ℕ) (hl : st.length = n) (h : ∀ a ∈ st, a ≤ B) :
    (encList encNat st).length ≤ n * (2 * B + 1) := by
  have := length_encList_le encNat st (b := B) (fun a ha => (encNat_len_le a).trans (h a ha))
  rw [hl] at this; exact this
theorem ranks_poly : ComputableInPolyTime ranks encND (encList encNat) := by
  have hcount : ComputableTidilyInPolyTime (fun d => nV d * nV d) encND encUnary :=
    (by fun_prop : ComputableInPolyTime (fun d => nV d * nV d) encND encUnary).tidy
  have hsz : ComputableTidilyInPolyTime (fun d => nV d * (2 * (nV d * nV d) + 1)) encND encUnary :=
    (by fun_prop : ComputableInPolyTime (fun d => nV d * (2 * (nV d * nV d) + 1)) encND encUnary).tidy
  have hinit : ComputableTidilyInPolyTime (fun d => List.replicate (nV d) 0) encND (encList encNat) :=
    (by fun_prop : ComputableInPolyTime (fun d => List.replicate (nV d) 0) encND (encList encNat)).tidy
  have hstep := rankStep_poly.tidy
  have := (ComputableTidilyInPolyTime.iterateWith_spec (par := fun d : NData => d)
    (count := fun d => nV d * nV d) (init := fun d => List.replicate (nV d) 0)
    (step := fun d r => rankStep d r) ComputableTidilyInPolyTime.id' hcount hinit hstep
    (fun d i st => st.length = nV d ∧ ∀ a ∈ st, a ≤ i)
    (fun d => ⟨by simp, fun a ha => by simp [List.mem_replicate] at ha; omega⟩)
    (fun d i st _ h => rankStep_inv d st i h.2) hsz.polyBounded
    (fun d i st hi h => encList_bound st (nV d) (nV d * nV d) h.1 (fun a ha => (h.2 a ha).trans hi))).1
  have he : ranks = fun x => (fun r => rankStep x r)^[nV x * nV x] (List.replicate (nV x) 0) := by
    funext x; rfl
  rw [he]; exact .of_tidy this
end P1
namespace P1
open NetworkEquilibriumCLS.LinearNash.DagCheck
open LinearChoresCLS.Codec
open Turing.MultiTapeTM
open Encoding (encRat)
attribute [local irreducible] nV nE nP eT eH eA pS pT
@[fun_prop] theorem eqUN_p {α : Type} {input : α ↪ List Bool} {l r : α → ℕ}
    (hl : ComputableInPolyTime l input encUnary) (hr : ComputableInPolyTime r input encNat) :
    ComputableInPolyTime (fun a => decide (l a = r a)) input encBool := by
  have h : (fun a => decide (l a = r a)) = fun a => decide (r a = l a) := by
    funext a; rw [decide_eq_decide]; omega
  rw [h]; exact eqNU_p hr hl
def bfL (d : NData) (wl : List ℕ) (s M : ℕ) : List ℕ := bf d (fun e => wl.getD e 0) s M
abbrev encBF : NData × List ℕ × ℕ × ℕ ↪ List Bool := encPair encND (encPair (encList encNat) (encPair encNat encNat))
theorem bfStepL_poly : ComputableInPolyTime (fun p : (NData × List ℕ) × List ℕ => bfStep p.1.1 (fun e => p.1.2.getD e 0) p.2)
    (encPair (encPair encND (encList encNat)) (encList encNat)) (encList encNat) := by
  unfold bfStep; fun_prop
theorem foldl_min_le (l : List ℕ) (init : ℕ) : l.foldl min init ≤ init := by
  induction l generalizing init with
  | nil => simp
  | cons a l ih => simp only [List.foldl_cons]; exact (ih _).trans (min_le_left _ _)
theorem bfStep_inv (d : NData) (w : ℕ → ℕ) (r : List ℕ) (M : ℕ) (h : ∀ a ∈ r, a ≤ M) :
    (bfStep d w r).length = nV d ∧ ∀ a ∈ bfStep d w r, a ≤ M := by
  refine ⟨by simp [bfStep], ?_⟩
  intro a ha
  simp only [bfStep, List.mem_map, List.mem_range] at ha
  obtain ⟨v, -, rfl⟩ := ha
  exact (foldl_min_le _ _).trans (getD_le r v M h)
theorem encNat_mono {a b : ℕ} (h : a ≤ b) : (encNat a).length ≤ (encNat b).length := by
  have := Nat.size_le_size h
  simpa [encNat_apply, Nat.size_eq_bits_len] using this
theorem bfL_poly : ComputableInPolyTime (fun p : NData × List ℕ × ℕ × ℕ => bfL p.1 p.2.1 p.2.2.1 p.2.2.2)
    encBF (encList encNat) := by
  have hinit : ComputableTidilyInPolyTime
      (fun p : NData × List ℕ × ℕ × ℕ => (List.range (nV p.1)).map fun v => if v = p.2.2.1 then 0 else p.2.2.2)
      encBF (encList encNat) := (by fun_prop : ComputableInPolyTime
      (fun p : NData × List ℕ × ℕ × ℕ => (List.range (nV p.1)).map fun v => if v = p.2.2.1 then 0 else p.2.2.2)
      encBF (encList encNat)).tidy
  have hcount : ComputableTidilyInPolyTime (fun p : NData × List ℕ × ℕ × ℕ => nV p.1) encBF encUnary :=
    (by fun_prop : ComputableInPolyTime (fun p : NData × List ℕ × ℕ × ℕ => nV p.1) encBF encUnary).tidy
  have hpar : ComputableTidilyInPolyTime (fun p : NData × List ℕ × ℕ × ℕ => (p.1, p.2.1)) encBF
      (encPair encND (encList encNat)) :=
    (by fun_prop : ComputableInPolyTime (fun p : NData × List ℕ × ℕ × ℕ => (p.1, p.2.1)) encBF
      (encPair encND (encList encNat))).tidy
  have := (ComputableTidilyInPolyTime.iterateWith_spec (par := fun p : NData × List ℕ × ℕ × ℕ => (p.1, p.2.1))
    (count := fun p => nV p.1)
    (init := fun p => (List.range (nV p.1)).map fun v => if v = p.2.2.1 then 0 else p.2.2.2)
    (step := fun q r => bfStep q.1 (fun e => q.2.getD e 0) r) hpar hcount hinit bfStepL_poly.tidy
    (fun p _ st => st.length = nV p.1 ∧ ∀ a ∈ st, a ≤ p.2.2.2)
    (fun p => ⟨by simp, fun a ha => by
      simp only [List.mem_map, List.mem_range] at ha
      obtain ⟨v, -, rfl⟩ := ha; split_ifs <;> omega⟩)
    (fun p i st _ h => bfStep_inv p.1 _ st p.2.2.2 h.2)
    (size := fun p => (encBF p).length * (2 * (encBF p).length + 1))
    (PolyBounded.self.mul ((PolyBounded.const 2).mul PolyBounded.self |>.add (PolyBounded.const 1)))
    (fun p i st hi h => ?_)).1
  · have he : (fun p : NData × List ℕ × ℕ × ℕ => bfL p.1 p.2.1 p.2.2.1 p.2.2.2) =
        fun p => (fun r => bfStep (p.1, p.2.1).1 (fun e => (p.1, p.2.1).2.getD e 0) r)^[nV p.1]
          ((List.range (nV p.1)).map fun v => if v = p.2.2.1 then 0 else p.2.2.2) := by
      funext p; rfl
    rw [he]; exact .of_tidy this
  · have h1 := length_encList_le encNat st (b := (encNat p.2.2.2).length) (fun a ha => encNat_mono (h.2 a ha))
    have hV : nV p.1 ≤ (encBF p).length := by
      have : (encUnary (nV p.1)).length ≤ (encBF p).length := by
        simp only [encBF, encND, length_encPair, nV]; omega
      simpa [encUnary_apply] using this
    have hM : (encNat p.2.2.2).length ≤ (encBF p).length := by
      simp only [encBF, length_encPair]; omega
    rw [h.1] at h1
    exact h1.trans (Nat.mul_le_mul hV (by omega))
@[fun_prop] theorem eqNN_p {α : Type} {input : α ↪ List Bool} {l r : α → ℕ}
    (hl : ComputableInPolyTime l input encNat) (hr : ComputableInPolyTime r input encNat) :
    ComputableInPolyTime (fun a => decide (l a = r a)) input encBool := by
  have h : (fun a => decide (l a = r a)) = fun a => (l a == r a) := by
    funext a; rw [beq_eq_decide]
  rw [h]; exact beqNN_p hl hr
@[fun_prop] theorem ranks_p {α : Type} {input : α ↪ List Bool} {d : α → NData}
    (hd : ComputableInPolyTime d input encND) : ComputableInPolyTime (fun a => ranks (d a)) input (encList encNat) :=
  ranks_poly.comp hd
@[fun_prop] theorem bfL_p {α : Type} {input : α ↪ List Bool} {d : α → NData} {wl : α → List ℕ} {s M : α → ℕ}
    (hd : ComputableInPolyTime d input encND) (hw : ComputableInPolyTime wl input (encList encNat))
    (hs : ComputableInPolyTime s input encNat) (hM : ComputableInPolyTime M input encNat) :
    ComputableInPolyTime (fun a => bfL (d a) (wl a) (s a) (M a)) input (encList encNat) :=
  bfL_poly.comp (f := fun p : NData × List ℕ × ℕ × ℕ => bfL p.1 p.2.1 p.2.2.1 p.2.2.2)
    (g := fun a => (d a, wl a, s a, M a)) (hd.prod (hw.prod (hs.prod hM)))
attribute [local irreducible] ranks bfL
theorem alphaOK_poly : ComputableInPolyTime alphaOK encND encBool := by
  unfold alphaOK; fun_prop
theorem simpleOK_poly : ComputableInPolyTime simpleOK encND encBool := by
  unfold simpleOK; fun_prop
theorem dagOK_poly : ComputableInPolyTime dagOK encND encBool := by
  unfold dagOK; fun_prop
theorem reachOK_eq (d : NData) : reachOK d =
    (List.range (nP d)).all fun i => decide ((bfL d [] (pS d i) 1).getD (pT d i) 1 = 0) := by
  unfold reachOK bfL
  have : (fun e : ℕ => ([] : List ℕ).getD e 0) = fun _ => 0 := by funext e; simp
  rw [this]
theorem reachOK_poly : ComputableInPolyTime reachOK encND encBool := by
  have h : reachOK = fun d => (List.range (nP d)).all fun i => decide ((bfL d [] (pS d i) 1).getD (pT d i) 1 = 0) := by
    funext d; exact reachOK_eq d
  rw [h]; fun_prop
theorem netOK_poly : ComputableInPolyTime netOK encND encBool := by
  have h1 := alphaOK_poly; have h2 := simpleOK_poly; have h3 := dagOK_poly; have h4 := reachOK_poly
  unfold netOK; fun_prop
theorem bfStep_congr (d : NData) (w w' : ℕ → ℕ) (h : ∀ e < nE d, w e = w' e) (r : List ℕ) :
    bfStep d w r = bfStep d w' r := by
  unfold bfStep
  congr 1; funext v; congr 1
  apply List.map_congr_left
  intro e he
  rw [List.mem_range] at he
  rw [h e he]
theorem bf_eq_bfL (d : NData) (w : ℕ → ℕ) (s M : ℕ) :
    bf d w s M = bfL d ((List.range (nE d)).map w) s M := by
  unfold bfL bf
  have : bfStep d w = bfStep d (fun e => ((List.range (nE d)).map w).getD e 0) := by
    funext r; apply bfStep_congr; intro e he; simp [he]
  rw [this]
end P1
namespace DagCheckP2
open LinearChoresCLS.Codec
open Turing.MultiTapeTM
open Encoding (encRat)
open NetworkEquilibriumCLS.LinearNash.DagCheck (natsOf entryVal entryRest entriesOf aparse aprint entryEnc AData)
theorem natsOf_poly : ComputableTidilyInPolyTime natsOf encBits (encPair (encList encNat) encBits) :=
  listOf_poly natVal natRest natVal_poly natRest_poly natRest_le
theorem natsOf_le (w : List Bool) : (natsOf w).2.length ≤ w.length :=
  (parseN_rest_le _ _ natRest_le _ _).trans (natRest_le _)
theorem entryVal_poly : ComputableTidilyInPolyTime entryVal encBits (encPair (encList encNat) encRat) :=
  natsOf_poly.fst'.prod (ratVal_poly.tidy.comp natsOf_poly.snd')
theorem entryRest_poly : ComputableTidilyInPolyTime entryRest encBits encBits :=
  ratRest_poly.comp natsOf_poly.snd'
theorem entryRest_le (w : List Bool) : (entryRest w).length ≤ w.length :=
  (ratRest_le _).trans (natsOf_le w)
theorem entriesOf_poly : ComputableTidilyInPolyTime entriesOf encBits
    (encPair (encList (encPair (encList encNat) encRat)) encBits) :=
  listOf_poly entryVal entryRest entryVal_poly entryRest_poly entryRest_le
theorem entriesOf_le (w : List Bool) : (entriesOf w).2.length ≤ w.length :=
  (parseN_rest_le _ _ entryRest_le _ _).trans (natRest_le _)
abbrev encAD : AData ↪ List Bool := encList (encList (encPair (encList encNat) encRat))
theorem aparse_poly : ComputableTidilyInPolyTime aparse encBits encAD :=
  (listOf_poly (fun w => (entriesOf w).1) (fun w => (entriesOf w).2) entriesOf_poly.fst'
    entriesOf_poly.snd' entriesOf_le).fst'
theorem lnNatList_poly :
    ComputableTidilyInPolyTime
      (fun l : List ℕ => NetworkEquilibriumCLS.LinearNash.encList
        NetworkEquilibriumCLS.LinearNash.encNat l) (encList encNat) encBits := by
  unfold NetworkEquilibriumCLS.LinearNash.encList
  exact ComputableTidilyInPolyTime.bitsAppend
    (lnNat_poly.comp (ComputableTidilyInPolyTime.unary_to_binary.comp
      (ComputableTidilyInPolyTime.length_list encNat)))
    (ComputableTidilyInPolyTime.flatMapToBitsWithInput ComputableTidilyInPolyTime.id'
      (lnNat_poly.comp (ComputableTidilyInPolyTime.snd _ _)))
theorem entryEnc_poly : ComputableTidilyInPolyTime entryEnc (encPair (encList encNat) encRat) encBits := by
  unfold entryEnc
  exact ComputableTidilyInPolyTime.bitsAppend (lnNatList_poly.comp (ComputableTidilyInPolyTime.fst _ _))
    (lnRat_poly.comp (ComputableTidilyInPolyTime.snd _ _))
theorem entryList_poly :
    ComputableTidilyInPolyTime
      (fun l : List (List ℕ × ℚ) => NetworkEquilibriumCLS.LinearNash.encList entryEnc l)
      (encList (encPair (encList encNat) encRat)) encBits := by
  unfold NetworkEquilibriumCLS.LinearNash.encList
  exact ComputableTidilyInPolyTime.bitsAppend
    (lnNat_poly.comp (ComputableTidilyInPolyTime.unary_to_binary.comp
      (ComputableTidilyInPolyTime.length_list _)))
    (ComputableTidilyInPolyTime.flatMapToBitsWithInput ComputableTidilyInPolyTime.id'
      (entryEnc_poly.comp (ComputableTidilyInPolyTime.snd _ _)))
theorem aprint_poly : ComputableTidilyInPolyTime aprint encAD encBits := by
  unfold aprint NetworkEquilibriumCLS.LinearNash.encList
  exact ComputableTidilyInPolyTime.bitsAppend
    (lnNat_poly.comp (ComputableTidilyInPolyTime.unary_to_binary.comp
      (ComputableTidilyInPolyTime.length_list _)))
    (ComputableTidilyInPolyTime.flatMapToBitsWithInput ComputableTidilyInPolyTime.id'
      (entryList_poly.comp (ComputableTidilyInPolyTime.snd _ _)))
end DagCheckP2
namespace DagCheckP2
open NetworkEquilibriumCLS.LinearNash.DagCheck
open LinearChoresCLS.Codec
open Turing.MultiTapeTM
open Encoding (encRat)
@[fun_prop] theorem getDb_p {α A : Type} {input : α ↪ List Bool} {encA : A ↪ List Bool}
    {l : α → List A} {i : α → ℕ} (dflt : A)
    (hl : ComputableInPolyTime l input (encList encA)) (hi : ComputableInPolyTime i input encNat) :
    ComputableInPolyTime (fun a => (l a).getD (i a) dflt) input encA :=
  ComputableInPolyTime.listGetD_binary dflt hl hi
@[fun_prop] theorem eTb_p {α : Type} {input : α ↪ List Bool} {d : α → NData} {e : α → ℕ}
    (hd : ComputableInPolyTime d input P1.encND) (he : ComputableInPolyTime e input encNat) :
    ComputableInPolyTime (fun a => eT (d a) (e a)) input encNat := by
  unfold eT; fun_prop
@[fun_prop] theorem eHb_p {α : Type} {input : α ↪ List Bool} {d : α → NData} {e : α → ℕ}
    (hd : ComputableInPolyTime d input P1.encND) (he : ComputableInPolyTime e input encNat) :
    ComputableInPolyTime (fun a => eH (d a) (e a)) input encNat := by
  unfold eH; fun_prop
@[fun_prop] theorem eAb_p {α : Type} {input : α ↪ List Bool} {d : α → NData} {e : α → ℕ}
    (hd : ComputableInPolyTime d input P1.encND) (he : ComputableInPolyTime e input encNat) :
    ComputableInPolyTime (fun a => eA (d a) (e a)) input encRat := by
  unfold eA; fun_prop
@[fun_prop] theorem nodupB_p {α : Type} {input : α ↪ List Bool} {l : α → List ℕ}
    (hl : ComputableInPolyTime l input (encList encNat)) :
    ComputableInPolyTime (fun a => nodupB (l a)) input encBool := by
  unfold nodupB; fun_prop
theorem getLast_cons_dec (x : ℕ) (l : List ℕ) (v : ℕ) :
    decide ((x :: l).getLast? = some v) = decide ((x :: l).getD l.length 0 = v) := by
  congr 1; apply propext
  rw [List.getLast?_eq_getElem?]
  simp [List.getD_eq_getElem?_getD]
theorem pathOK_eq (d : NData) (i : ℕ) (es : List ℕ) : pathOK d i es =
    (es.all (fun e => decide (e < nE d)) &&
    (List.range es.length).all (fun j =>
      decide (eT d (es.getD j 0) = (pS d i :: es.map (eH d)).getD j 0)) &&
    nodupB (pS d i :: es.map (eH d)) &&
    decide ((pS d i :: es.map (eH d)).getD es.length 0 = pT d i)) := by
  unfold pathOK; rw [getLast_cons_dec, List.length_map]
attribute [local irreducible] nV nE nP eT eH eA pS pT nodupB
@[fun_prop] theorem pathOK_p {α : Type} {input : α ↪ List Bool} {d : α → NData} {i : α → ℕ}
    {es : α → List ℕ}
    (hd : ComputableInPolyTime d input P1.encND) (hi : ComputableInPolyTime i input encUnary)
    (hes : ComputableInPolyTime es input (encList encNat)) :
    ComputableInPolyTime (fun a => pathOK (d a) (i a) (es a)) input encBool := by
  simp only [pathOK_eq]
  fun_prop
theorem natProd_eq {β : Type} (l : List β) (f : β → ℕ) :
    (l.map f).prod = ((l.map fun x => (f x : ℤ)).prod).toNat := by
  rw [show (fun x => (f x : ℤ)) = (fun n : ℕ => (n : ℤ)) ∘ f from rfl, ← List.map_map,
    ← Nat.cast_list_prod, Int.toNat_natCast]
theorem dP_eq (a : AData) : dP a = ((a.flatten.map fun en => (en.2.den : ℤ)).prod).toNat := by
  unfold dP; exact natProd_eq _ _
theorem dA_eq (d : NData) : dA d = (((List.range (nE d)).map fun e => ((eA d e).den : ℤ)).prod).toNat := by
  unfold dA; exact natProd_eq _ _
@[fun_prop] theorem dP_p {α : Type} {input : α ↪ List Bool} {a : α → AData}
    (ha : ComputableInPolyTime a input encAD) :
    ComputableInPolyTime (fun x => dP (a x)) input encNat := by
  simp only [dP_eq]
  fun_prop
@[fun_prop] theorem dA_p {α : Type} {input : α ↪ List Bool} {d : α → NData}
    (hd : ComputableInPolyTime d input P1.encND) :
    ComputableInPolyTime (fun x => dA (d x)) input encNat := by
  simp only [dA_eq]
  fun_prop
@[fun_prop] theorem scaleN_p {α : Type} {input : α ↪ List Bool} {q : α → ℚ} {D : α → ℕ}
    (hq : ComputableInPolyTime q input encRat) (hD : ComputableInPolyTime D input encNat) :
    ComputableInPolyTime (fun x => scaleN (q x) (D x)) input encNat := by
  unfold scaleN
  fun_prop
attribute [local irreducible] dP dA scaleN
@[fun_prop] theorem entries_p {α : Type} {input : α ↪ List Bool} {a : α → AData} {i : α → ℕ}
    (ha : ComputableInPolyTime a input encAD) (hi : ComputableInPolyTime i input encUnary) :
    ComputableInPolyTime (fun x => entries (a x) (i x)) input (encList (encPair (encList encNat) encRat)) := by
  unfold entries; fun_prop
attribute [local irreducible] entries
@[fun_prop] theorem useN_p {α : Type} {input : α ↪ List Bool} {a : α → AData} {j e : α → ℕ}
    (ha : ComputableInPolyTime a input encAD) (hj : ComputableInPolyTime j input encUnary)
    (he : ComputableInPolyTime e input encNat) :
    ComputableInPolyTime (fun x => useN (a x) (j x) (e x)) input encNat := by
  unfold useN; fun_prop
attribute [local irreducible] useN
@[fun_prop] theorem wN_p {α : Type} {input : α ↪ List Bool} {d : α → NData} {a : α → AData}
    {i e : α → ℕ}
    (hd : ComputableInPolyTime d input P1.encND) (ha : ComputableInPolyTime a input encAD)
    (hi : ComputableInPolyTime i input encUnary) (he : ComputableInPolyTime e input encNat) :
    ComputableInPolyTime (fun x => wN (d x) (a x) (i x) (e x)) input encNat := by
  unfold wN; fun_prop
attribute [local irreducible] wN
@[fun_prop] theorem costN_p {α : Type} {input : α ↪ List Bool} {d : α → NData} {a : α → AData}
    {i : α → ℕ} {es : α → List ℕ}
    (hd : ComputableInPolyTime d input P1.encND) (ha : ComputableInPolyTime a input encAD)
    (hi : ComputableInPolyTime i input encUnary) (hes : ComputableInPolyTime es input (encList encNat)) :
    ComputableInPolyTime (fun x => costN (d x) (a x) (i x) (es x)) input encNat := by
  unfold costN; fun_prop
attribute [local irreducible] costN
@[fun_prop] theorem expN_p {α : Type} {input : α ↪ List Bool} {d : α → NData} {a : α → AData}
    {i : α → ℕ}
    (hd : ComputableInPolyTime d input P1.encND) (ha : ComputableInPolyTime a input encAD)
    (hi : ComputableInPolyTime i input encUnary) :
    ComputableInPolyTime (fun x => expN (d x) (a x) (i x)) input encNat := by
  unfold expN; fun_prop
end DagCheckP2
namespace DagCheckP2
open NetworkEquilibriumCLS.LinearNash.DagCheck
open LinearChoresCLS.Codec
open Turing.MultiTapeTM
open Encoding (encRat)
theorem bfStep_congr (d : NData) (w w' : ℕ → ℕ) (h : ∀ e < nE d, w e = w' e) :
    bfStep d w = bfStep d w' := by
  funext dist; unfold bfStep
  congr 1; funext v
  congr 1
  refine List.map_congr_left fun e he => ?_
  rw [h e (List.mem_range.1 he)]
theorem bestN_eq (d : NData) (a : AData) (i : ℕ) : bestN d a i =
    (P1.bfL d ((List.range (nE d)).map (wN d a i)) (pS d i)
      (1 + ((List.range (nE d)).map (wN d a i)).sum)).getD (pT d i) 0 := by
  unfold bestN P1.bfL bf
  rw [bfStep_congr d (wN d a i) (fun e => ((List.range (nE d)).map (wN d a i)).getD e 0)
    (fun e he => by simp [List.getD_eq_getElem?_getD, he])]
attribute [local irreducible] nV nE nP eT eH eA pS pT nodupB dP dA scaleN entries useN wN costN expN P1.bfL
@[fun_prop] theorem bestN_p {α : Type} {input : α ↪ List Bool} {d : α → NData} {a : α → AData}
    {i : α → ℕ}
    (hd : ComputableInPolyTime d input P1.encND) (ha : ComputableInPolyTime a input encAD)
    (hi : ComputableInPolyTime i input encUnary) :
    ComputableInPolyTime (fun x => bestN (d x) (a x) (i x)) input encNat := by
  simp only [bestN_eq]
  fun_prop
attribute [local irreducible] bestN pathOK
theorem ansOK_poly : ComputableInPolyTime (fun q : NData × AData => ansOK q.1 q.2)
    (encPair P1.encND encAD) encBool := by
  unfold ansOK; fun_prop
end DagCheckP2
namespace P1asm
open NetworkEquilibriumCLS.LinearNash.DagCheck
open LinearChoresCLS.Codec
open Turing.MultiTapeTM
open Encoding (encRat)
open P1 DagCheckP2
@[fun_prop] theorem nparse_p {α : Type} {input : α ↪ List Bool} {f : α → List Bool}
    (hf : ComputableInPolyTime f input encBits) :
    ComputableInPolyTime (fun a => nparse (f a)) input encND := nparse_poly.comp hf
@[fun_prop] theorem aparse_p {α : Type} {input : α ↪ List Bool} {f : α → List Bool}
    (hf : ComputableInPolyTime f input encBits) :
    ComputableInPolyTime (fun a => aparse (f a)) input encAD := (ComputableInPolyTime.of_tidy aparse_poly).comp hf
@[fun_prop] theorem nprint_p {α : Type} {input : α ↪ List Bool} {f : α → NData}
    (hf : ComputableInPolyTime f input encND) :
    ComputableInPolyTime (fun a => nprint (f a)) input encBits := nprint_poly.comp hf
@[fun_prop] theorem aprint_p {α : Type} {input : α ↪ List Bool} {f : α → AData}
    (hf : ComputableInPolyTime f input encAD) :
    ComputableInPolyTime (fun a => aprint (f a)) input encBits := (ComputableInPolyTime.of_tidy aprint_poly).comp hf
@[fun_prop] theorem nshape_p {α : Type} {input : α ↪ List Bool} {f : α → NData}
    (hf : ComputableInPolyTime f input encND) :
    ComputableInPolyTime (fun a => nshape (f a)) input encBool := nshape_poly.comp hf
@[fun_prop] theorem netOK_p {α : Type} {input : α ↪ List Bool} {f : α → NData}
    (hf : ComputableInPolyTime f input encND) :
    ComputableInPolyTime (fun a => netOK (f a)) input encBool := netOK_poly.comp hf
@[fun_prop] theorem ansOK_p {α : Type} {input : α ↪ List Bool} {f : α → NData} {g : α → AData}
    (hf : ComputableInPolyTime f input encND) (hg : ComputableInPolyTime g input encAD) :
    ComputableInPolyTime (fun a => ansOK (f a) (g a)) input encBool :=
  ansOK_poly.comp (f := fun q : NData × AData => ansOK q.1 q.2) (g := fun a => (f a, g a)) (hf.prod hg)
attribute [local irreducible] nparse nprint aparse aprint nshape netOK ansOK nP
end P1asm
namespace NetworkEquilibriumCLS.LinearNash.DagCheck
open P1asm P1 DagCheckP2
open Turing.MultiTapeTM
attribute [local irreducible] nparse nprint aparse aprint nshape netOK ansOK nP
theorem dagCheck_poly' (k : ℕ) :
    ComputableInPolyTime (fun p : List Bool × List Bool => dagCheck k p.1 p.2)
      (encPair encBits encBits) encBool := by
  unfold dagCheck; fun_prop
end NetworkEquilibriumCLS.LinearNash.DagCheck
open Turing.MultiTapeTM
theorem solution (k : ℕ) :
    ComputableInPolyTime (fun p : List Bool × List Bool => NetworkEquilibriumCLS.LinearNash.DagCheck.dagCheck k p.1 p.2)
      (encPair encBits encBits) encBool :=
  NetworkEquilibriumCLS.LinearNash.DagCheck.dagCheck_poly' k
