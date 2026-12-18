-- Prove2me | solution 1 for IdentifyControl.RawEncoding.fp_represents
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T23:05:42.176953+00:00
-- url     : https://prove2.me/submissions/d8161dfe-4b06-4232-a71d-3fba80cdb7cb

import Definitions.hex_a3.hex_a8.Def_IdentifyControl_RawEncoding
import Definitions.hex_63.hex_56.Def_IdentifyControl_ThreeCopies
import Definitions.hex_8c.hex_ee.Def_IdentifyControl_PathInterdiction

set_option autoImplicit false

-- ===== Solutions/N_ICR1.lean =====
section

set_option autoImplicit false
set_option linter.unusedSectionVars false

open IdentifyControl IdentifyControl.RawEncoding

/-! # Raw (ℕ-level) instances and their typed representations -/

namespace ICR

section lists
variable {α β : Type}

lemma idxOf_of_getElem? [BEq α] [LawfulBEq α] {l : List α} (hnd : l.Nodup) {i : ℕ} {a : α}
    (h : l[i]? = some a) : l.idxOf a = i := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 h
  exact hnd.idxOf_getElem i hi

lemma getElem?_flatMap_block (M : ℕ) : ∀ (K : ℕ) (f : ℕ → List β), (∀ c < K, (f c).length = M) →
    ∀ c < K, ∀ j < M, ((List.range K).flatMap f)[c * M + j]? = (f c)[j]? := by
  intro K
  induction K with
  | zero => intro f _ c hc; omega
  | succ K ih =>
    intro f hf c hc j hj
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    have hlen : ((List.range K).flatMap f).length = K * M := by
      rw [List.length_flatMap]
      have : ∀ c ∈ List.range K, (f c).length = M := fun c hc => hf c (by simp at hc; omega)
      rw [List.map_congr_left this]; simp
    by_cases hcK : c < K
    · rw [List.getElem?_append_left (by rw [hlen]; nlinarith)]
      exact ih f (fun c hc => hf c (by omega)) c hcK j hj
    · have : c = K := by omega
      subst this
      rw [List.getElem?_append_right (by rw [hlen]; omega), hlen]
      simp

lemma length_flatMap_block (M K : ℕ) (f : ℕ → List β) (hf : ∀ c < K, (f c).length = M) :
    ((List.range K).flatMap f).length = K * M := by
  rw [List.length_flatMap]
  have : ∀ c ∈ List.range K, (f c).length = M := fun c hc => hf c (by simp at hc; omega)
  rw [List.map_congr_left this]; simp

end lists

end ICR

end

-- ===== Solutions/N_ICR2.lean =====
section

set_option autoImplicit false
set_option linter.unusedSectionVars false

open IdentifyControl IdentifyControl.ThreeCopies
open IdentifyControl.RawEncoding

/-! # The raw three-copy stage -/

namespace ICR

section lists
variable {α : Type} [BEq α] [LawfulBEq α]

lemma map_idxOf {l : List α} (hnd : l.Nodup) : l.map l.idxOf = List.range l.length := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.getElem_map, List.getElem_range]
  exact hnd.idxOf_getElem i (by simpa using h1)

lemma idxOf_inj {l : List α} {a b : α} (ha : a ∈ l) (hb : b ∈ l) (h : l.idxOf a = l.idxOf b) :
    a = b := by
  have h1 := List.idxOf_lt_length_iff.2 ha
  have e1 : l[l.idxOf a] = a := List.getElem_idxOf h1
  have e2 : l[l.idxOf b]'(List.idxOf_lt_length_iff.2 hb) = b := List.getElem_idxOf _
  rw [← e1, ← e2]; congr 1

end lists

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- the numbering of the three copies -/
def ι2 (ι : V → ℕ) (N : ℕ) (x : Fin 3 × V) : ℕ := x.1.val * N + ι x.2

/-- the enumeration of the arcs of the three copies -/
def enum2 (enum : List E) : List (Fin 3 × E) :=
  (List.range 3).flatMap (fun c => if h : c < 3 then enum.map (fun e => ((⟨c, h⟩ : Fin 3), e)) else [])

lemma enum2_block (enum : List E) (c : Fin 3) (j : ℕ) (hj : j < enum.length) :
    (enum2 enum)[c.val * enum.length + j]? = some (c, enum[j]) := by
  rw [enum2, getElem?_flatMap_block enum.length 3 _ (fun c hc => by simp [hc]) c.val c.isLt j hj]
  simp [c.isLt, hj]

lemma idx2 {enum : List E} (hnd : enum.Nodup) (hall : ∀ e, e ∈ enum) (hnd2 : (enum2 enum).Nodup)
    (c : Fin 3) (e : E) :
    @List.idxOf _ instBEqOfDecidableEq (c, e) (enum2 enum) = c.val * enum.length + enum.idxOf e := by
  apply @idxOf_of_getElem? _ instBEqOfDecidableEq _ _ hnd2
  have h := List.idxOf_lt_length_iff.2 (hall e)
  rw [enum2_block enum c _ h, List.getElem_idxOf h]

lemma enum2_nodup {enum : List E} (hnd : enum.Nodup) : (enum2 enum).Nodup := by
  rw [enum2, List.nodup_flatMap]
  refine ⟨fun c hc => ?_, ?_⟩
  · split
    · exact hnd.map (fun a b h => by simpa using h)
    · exact List.nodup_nil
  · refine List.nodup_range.pairwise_of_forall_ne (fun c hc c' hc' hne => ?_)
    rw [Function.onFun, List.disjoint_left]
    intro x hx hx'
    split at hx <;> split at hx' <;> simp only [List.mem_map, List.not_mem_nil] at hx hx'
    · obtain ⟨a, -, rfl⟩ := hx
      obtain ⟨a', -, h⟩ := hx'
      simp only [Prod.mk.injEq, Fin.mk.injEq] at h
      exact hne h.1.symm
    all_goals exact hx.elim

lemma enum2_complete {enum : List E} (hall : ∀ e, e ∈ enum) (x : Fin 3 × E) : x ∈ enum2 enum := by
  rw [enum2, List.mem_flatMap]
  refine ⟨x.1.val, List.mem_range.2 x.1.isLt, ?_⟩
  simp only [x.1.isLt, dif_pos, List.mem_map]
  exact ⟨x.2, hall x.2, rfl⟩

lemma ι2_inj {ι : V → ℕ} {N : ℕ} (hι : Function.Injective ι) (hlt : ∀ v, ι v < N) :
    Function.Injective (ι2 ι N) := by
  rintro ⟨c, v⟩ ⟨c', v'⟩ h
  simp only [ι2] at h
  have h1 := hlt v; have h2 := hlt v'
  have hc : c = c' := by
    fin_cases c <;> fin_cases c' <;> simp at h ⊢ <;> omega
  subst hc
  have : ι v = ι v' := by omega
  rw [hι this]

lemma rnu_spec {ι : V → ℕ} {N : ℕ} (hι : Function.Injective ι) (s t : V) (c : Fin 3) (v : V) :
    rnu N (ι s) (ι t) c.val (ι v) = ι2 ι N (nu s t c v) := by
  simp only [rnu, nu, ι2]
  fin_cases c <;> simp [hι.eq_iff] <;> split_ifs <;> simp_all

theorem rep2 {D : Digraph V E} {s t : V} {L : List (E × E)} {Eb : E → Bool} {ι : V → ℕ}
    {enum : List E} {r : RFP} (h : RepAt D s t L Eb ι enum r) :
    RepAt (D2 D s t) (0, s) (2, t) (L2 D enum L) (fun x => decide (x.1 = 2)) (ι2 ι r.1)
      (enum2 enum) (st2 r) := by
  obtain ⟨hι, hlt, hnd, hall, hA, hs, ht, hL, -⟩ := h
  have hnd2 := enum2_nodup hnd
  have hM : r.2.1.length = enum.length := by rw [hA]; simp
  have hidx := idx2 hnd hall hnd2
  refine ⟨ι2_inj hι hlt, fun x => ?_, hnd2, enum2_complete hall, ?_, ?_, ?_, ?_, ?_⟩
  · have := hlt x.2; have := x.1.isLt
    simp only [ι2, st2]
    have : x.1.val * r.1 ≤ 2 * r.1 := Nat.mul_le_mul_right _ (by omega)
    omega
  · simp only [st2, enum2, List.map_flatMap]
    apply List.flatMap_congr
    intro c hc
    have hc' : c < 3 := List.mem_range.1 hc
    simp only [hc', dif_pos, List.map_map, hA, hs, ht]
    apply List.map_congr_left
    intro e _
    simp only [Function.comp, D2]
    exact Prod.ext (rnu_spec hι s t ⟨c, hc'⟩ _) (rnu_spec hι s t ⟨c, hc'⟩ _)
  · simp [st2, hs, ι2]
  · simp [st2, ht, ι2]
  · simp only [st2, L2, List.map_append, List.map_map]
    congr 1
    · rw [hL, List.map_map]
      apply List.map_congr_left
      intro p _
      simp [hidx, hM]
    · -- the common-tail pairs
      have base : (List.range r.2.1.length).flatMap (fun i => (List.range r.2.1.length).map (fun j => (i, j))) =
          (enum.flatMap (fun e => enum.map (fun e' => (e, e')))).map
            (fun p => (enum.idxOf p.1, enum.idxOf p.2)) := by
        rw [hM, ← map_idxOf hnd, List.flatMap_map, List.map_flatMap]
        apply List.flatMap_congr; intro e _
        rw [List.map_map, List.map_map]; rfl
      rw [base, List.filter_map, List.flatMap_map, List.map_flatMap]
      have hf : List.filter ((fun q => decide (q.1 ≠ q.2 ∧ (r.2.1.getD q.1 (0, 0)).1 =
            (r.2.1.getD q.2 (0, 0)).1)) ∘ fun p => (enum.idxOf p.1, enum.idxOf p.2))
            (enum.flatMap (fun e => enum.map (fun e' => (e, e')))) =
          List.filter (fun p => decide (p.1 ≠ p.2 ∧ D.tail p.1 = D.tail p.2))
            (enum.flatMap (fun e => enum.map (fun e' => (e, e')))) := by
        apply List.filter_congr
        intro p hp
        obtain ⟨e, e'⟩ := p
        simp only [Function.comp, decide_eq_decide]
        have g1 : r.2.1.getD (enum.idxOf e) (0, 0) = (ι (D.tail e), ι (D.head e)) := by
          rw [hA, List.getD_eq_getElem?_getD, List.getElem?_map,
            List.getElem?_eq_getElem (List.idxOf_lt_length_iff.2 (hall e))]
          simp [List.getElem_idxOf]
        have g2 : r.2.1.getD (enum.idxOf e') (0, 0) = (ι (D.tail e'), ι (D.head e')) := by
          rw [hA, List.getD_eq_getElem?_getD, List.getElem?_map,
            List.getElem?_eq_getElem (List.idxOf_lt_length_iff.2 (hall e'))]
          simp [List.getElem_idxOf]
        rw [g1, g2]
        simp only [hι.eq_iff]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨fun h => h1 (by rw [h]), h2⟩
        · rintro ⟨h1, h2⟩; exact ⟨fun h => h1 (idxOf_inj (hall _) (hall _) h), h2⟩
      rw [hf]
      apply List.flatMap_congr
      intro p _
      simp [hidx, hM]
  · simp only [st2, enum2, List.map_flatMap]
    apply List.flatMap_congr
    intro c hc
    have hc' : c < 3 := List.mem_range.1 hc
    simp only [hc', dif_pos, List.map_map, hA]
    apply List.map_congr_left
    intro e _
    simp [Fin.ext_iff]

end ICR

end

-- ===== Solutions/N_ICR3.lean =====
section

set_option autoImplicit false
set_option linter.unusedSectionVars false

open IdentifyControl
open IdentifyControl.RawEncoding

/-! # Raw instances from labelled nodes and arcs -/

namespace ICR

lemma idxOf_map_inj {α β : Type} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β] {f : α → β}
    (hf : Function.Injective f) (l : List α) (a : α) : (l.map f).idxOf (f a) = l.idxOf a := by
  induction l with
  | nil => simp
  | cons x l ih =>
    by_cases h : x = a
    · subst h; simp
    · have : f x ≠ f a := fun e => h (hf e)
      rw [List.map_cons, List.idxOf_cons_ne _ this, List.idxOf_cons_ne _ h, ih]

variable {V E : Type} [DecidableEq E]

theorem rep_asm (D : Digraph V E) (s t : V) (L : List (E × E)) (Eb : E → Bool)
    (nl : V → List ℕ) (hnl : Function.Injective nl) (Ln : List (List ℕ)) (hLn : ∀ v, nl v ∈ Ln)
    (al : E → List ℕ) (hal : Function.Injective al) (enum : List E) (hnd : enum.Nodup)
    (hall : ∀ e, e ∈ enum) :
    RepAt D s t L Eb (fun v => ix Ln (nl v)) enum
      (asm Ln (enum.map (fun e => (nl (D.tail e), nl (D.head e)))) (nl s) (nl t) (enum.map al)
        (L.map (fun p => (al p.1, al p.2))) (enum.map Eb)) := by
  refine ⟨?_, fun v => @List.idxOf_lt_length_iff _ instBEqOfDecidableEq _ _ _ |>.2 (hLn v), hnd, hall, ?_, rfl, rfl, ?_, rfl⟩
  · intro v w h
    exact hnl (@idxOf_inj _ instBEqOfDecidableEq _ _ _ _ (hLn v) (hLn w) h)
  · simp [asm]
  · simp only [asm, List.map_map]
    congr 1
    funext p
    exact Prod.ext (@idxOf_map_inj _ _ _ _ instBEqOfDecidableEq _ _ hal _ _)
      (@idxOf_map_inj _ _ _ _ instBEqOfDecidableEq _ _ hal _ _)

end ICR

end

-- ===== Solutions/N_ICR4.lean =====
section

set_option autoImplicit false
set_option linter.unusedSectionVars false

open IdentifyControl IdentifyControl.PathInterdiction BudgetCoreExchange
open IdentifyControl.RawEncoding

/-! # The raw Theorem C.1 stage: typed side -/

namespace ICR

variable (ψ : DNF)

def xaC : XA → ℕ
  | .inT => 0 | .midT => 1 | .outT => 2 | .inF => 3 | .midF => 4 | .outF => 5
  | .sT => 6 | .crossTF => 7 | .outFt => 8

def yaC : YA → ℕ
  | .inT => 0 | .outT => 1 | .inF => 2 | .outF => 3

lemma xaC_inj : Function.Injective xaC := by
  intro a b h; cases a <;> cases b <;> simp_all [xaC]

lemma yaC_inj : Function.Injective yaC := by
  intro a b h; cases a <;> cases b <;> simp_all [yaC]

/-- arc labels -/
def al1 : AE ψ → List ℕ
  | .su1 => [0]
  | .xa i a => [1, i.val, xaC a]
  | .ya i a => [2, i.val, yaC a]
  | .wl j p o => [3, j.val, p.val, o.toNat]

/-- node labels -/
def nl1 : NV ψ → List ℕ
  | .s => [0]
  | .t => [1]
  | .J k => [2, k.val]
  | .X i q => [3, i.val, q.val]
  | .Y i b => [4, i.val, b.toNat]
  | .W j p => [5, j.val, p.val]

lemma toNat_inj {a b : Bool} (h : a.toNat = b.toNat) : a = b := by
  cases a <;> cases b <;> simp_all

lemma al1_inj : Function.Injective (al1 ψ) := by
  intro a b h
  cases a with
  | su1 => cases b <;> simp_all [al1]
  | xa i a =>
    cases b with
    | xa i' a' =>
      simp only [al1, List.cons.injEq, and_true, true_and] at h
      obtain ⟨h1, h2⟩ := h
      rw [Fin.ext h1, xaC_inj h2]
    | _ => simp_all [al1]
  | ya i a =>
    cases b with
    | ya i' a' =>
      simp only [al1, List.cons.injEq, and_true, true_and] at h
      obtain ⟨h1, h2⟩ := h
      rw [Fin.ext h1, yaC_inj h2]
    | _ => simp_all [al1]
  | wl j p o =>
    cases b with
    | wl j' p' o' =>
      simp only [al1, List.cons.injEq, and_true, true_and] at h
      obtain ⟨h1, h2, h3⟩ := h
      obtain rfl : j = j' := Fin.ext h1
      obtain rfl : p = p' := Fin.ext h2
      rw [toNat_inj h3]
    | _ => simp_all [al1]

lemma nl1_inj : Function.Injective (nl1 ψ) := by
  intro a b h
  cases a with
  | s => cases b <;> simp_all [nl1]
  | t => cases b <;> simp_all [nl1]
  | J k => cases b with
    | J k' => simp only [nl1, List.cons.injEq, and_true, true_and] at h; rw [Fin.ext h]
    | _ => simp_all [nl1]
  | X i q => cases b with
    | X i' q' =>
      simp only [nl1, List.cons.injEq, and_true, true_and] at h
      rw [Fin.ext h.1, Fin.ext h.2]
    | _ => simp_all [nl1]
  | Y i q => cases b with
    | Y i' q' =>
      simp only [nl1, List.cons.injEq, and_true, true_and] at h
      rw [Fin.ext h.1, toNat_inj h.2]
    | _ => simp_all [nl1]
  | W j p => cases b with
    | W j' p' =>
      simp only [nl1, List.cons.injEq, and_true, true_and] at h
      obtain ⟨h1, h2⟩ := h
      obtain rfl : j = j' := Fin.ext h1
      obtain rfl : p = p' := Fin.ext h2
      rfl
    | _ => simp_all [nl1]

/-- the arc enumeration -/
def enum1 : List (AE ψ) :=
  [.su1] ++ (List.finRange ψ.n).flatMap (fun i => [.xa i .inT, .xa i .midT, .xa i .outT,
      .xa i .inF, .xa i .midF, .xa i .outF, .xa i .sT, .xa i .crossTF, .xa i .outFt]) ++
    (List.finRange ψ.m).flatMap (fun i => [.ya i .inT, .ya i .outT, .ya i .inF, .ya i .outF]) ++
    (List.finRange ψ.terms.length).flatMap (fun j =>
      (List.finRange (lens ψ j)).flatMap (fun p => [.wl j p false, .wl j p true]))

lemma enum1_complete (e : AE ψ) : e ∈ enum1 ψ := by
  rcases e with _ | ⟨i, a⟩ | ⟨i, a⟩ | ⟨j, p, o⟩
  · simp [enum1]
  · cases a <;> simp [enum1]
  · cases a <;> simp [enum1]
  · cases o <;> simp [enum1]

lemma pw_fin {β : Type} {n : ℕ} (f : Fin n → List β) (h : ∀ a b, a ≠ b → (f a).Disjoint (f b)) :
    (List.finRange n).Pairwise (fun a b => (f a).Disjoint (f b)) :=
  (List.nodup_finRange n).pairwise_of_forall_ne (fun a _ b _ hab => h a b hab)

lemma enum1_nodup : (enum1 ψ).Nodup := by
  simp only [enum1, List.nodup_append, List.nodup_flatMap, List.mem_finRange, forall_const]
  refine ⟨⟨⟨by simp, ⟨fun i => by simp, pw_fin _ (fun a b h => by simp [Ne.symm h])⟩,
    by aesop⟩, ⟨fun i => by simp, pw_fin _ (fun a b h => by simp [Ne.symm h])⟩,
    by aesop⟩, ⟨fun j => ⟨fun p => by simp, pw_fin _ (fun a b h => by simp [Ne.symm h])⟩,
    pw_fin _ (fun a b h => ?_)⟩, by aesop⟩
  simp only [List.disjoint_left, List.mem_flatMap, List.mem_finRange, true_and, List.mem_cons,
    List.not_mem_nil, or_false, forall_exists_index]
  rintro x p (rfl | rfl) ⟨q, h1 | h1⟩ <;> simp at h1 <;> exact h h1.1

end ICR

end

-- ===== Solutions/N_ICR5.lean =====
section

set_option autoImplicit false
set_option linter.unusedSectionVars false

open IdentifyControl IdentifyControl.PathInterdiction BudgetCoreExchange
open IdentifyControl.RawEncoding

/-! # The raw Theorem C.1 stage: raw side -/

namespace ICR

lemma fr_map {β : Type} (n : ℕ) (F : ℕ → β) :
    (List.finRange n).map (fun i => F i.val) = (List.range n).map F := by
  rw [← List.map_coe_finRange_eq_range, List.map_map]; rfl

lemma fr_flatMap {β : Type} (n : ℕ) (F : ℕ → List β) :
    (List.finRange n).flatMap (fun i => F i.val) = (List.range n).flatMap F := by
  simp only [List.flatMap, ← fr_map n F]

lemma fr_flatMap' {β : Type} (n : ℕ) (G : Fin n → List β) (F : ℕ → List β) (h : ∀ i : Fin n, G i = F i.val) :
    (List.finRange n).flatMap G = (List.range n).flatMap F := by
  rw [← fr_flatMap]; congr 1; funext i; exact h i

lemma fr_map' {β : Type} (n : ℕ) (G : Fin n → β) (F : ℕ → β) (h : ∀ i : Fin n, G i = F i.val) :
    (List.finRange n).map G = (List.range n).map F := by
  rw [← fr_map]; congr 1; funext i; exact h i


variable (ψ : DNF)

lemma len_data : (dataQ ψ).2.2.length = ψ.terms.length := by simp [dataQ]

lemma getD_data (j : Fin ψ.terms.length) : (dataQ ψ).2.2.getD j.val [] = (ψ.terms.get j).map atom := by
  simp [dataQ, List.getD_eq_getElem?_getD]

lemma tlen_data (j : Fin ψ.terms.length) : tlen (dataQ ψ) j.val = lens ψ j := by
  rw [tlen, getD_data]; simp [lens]

lemma KK_data : KK (dataQ ψ) = ψ.n + ψ.m + ψ.terms.length := by simp [KK, dataQ]

lemma nl1_jn (k : ℕ) : nl1 ψ (jn k) = jl (ψ.n + ψ.m + ψ.terms.length) k := by
  unfold jn jl; split <;> simp [nl1, *]

lemma nl1_mem (v : NV ψ) : nl1 ψ v ∈ Ln1 (dataQ ψ) := by
  rcases v with _ | _ | k | ⟨i, q⟩ | ⟨i, b⟩ | ⟨j, p⟩
  · simp [Ln1, nl1]
  · simp [Ln1, nl1]
  · simp [Ln1, nl1, KK_data]
  · unfold Ln1
    apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_right
    simp only [nl1, List.mem_flatMap, List.mem_range]
    refine ⟨i.val, by simp [dataQ], ?_⟩
    have := q.isLt
    interval_cases (q.val) <;> simp
  · unfold Ln1
    apply List.mem_append_left; apply List.mem_append_right
    simp only [nl1, List.mem_flatMap, List.mem_range]
    refine ⟨i.val, by simp [dataQ], ?_⟩
    cases b <;> simp
  · unfold Ln1
    apply List.mem_append_right
    simp only [nl1, List.mem_flatMap, List.mem_range, List.mem_map]
    refine ⟨j.val, by simp [dataQ], p.val, by rw [tlen_data]; exact p.isLt, rfl⟩

lemma data_n : (dataQ ψ).1 = ψ.n := rfl
lemma data_m : (dataQ ψ).2.1 = ψ.m := rfl

lemma Ea1_eq : (enum1 ψ).map (fun e => (nl1 ψ ((Dψ ψ).tail e), nl1 ψ ((Dψ ψ).head e))) = Ea1 (dataQ ψ) := by
  unfold enum1 Ea1
  simp only [List.map_append, List.map_flatMap, len_data, data_n, data_m, KK_data]
  refine congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) ?_ ?_) ?_) ?_
  · simp only [Dψ, D1, tl1, hd1, nl1_jn, List.map_cons, List.map_nil, ite_true, ite_false, Bool.false_eq_true]; simp [nl1]
  · apply fr_flatMap'; intro i
    simp only [Dψ, D1, tl1, hd1, nl1_jn, List.map_cons, List.map_nil, ite_true, ite_false, Bool.false_eq_true]; simp [nl1, xr]
  · apply fr_flatMap'; intro i
    simp only [Dψ, D1, tl1, hd1, nl1_jn, List.map_cons, List.map_nil, ite_true, ite_false, Bool.false_eq_true]; simp [nl1, yr]
  · apply fr_flatMap'; intro j
    rw [tlen_data]
    apply fr_flatMap'; intro p
    simp only [Dψ, D1, tl1, hd1, nl1_jn, List.map_cons, List.map_nil, ite_true, ite_false, Bool.false_eq_true]; simp [nl1, wr]

lemma El1_eq : (enum1 ψ).map (al1 ψ) = El1 (dataQ ψ) := by
  unfold enum1 El1
  simp only [List.map_append, List.map_flatMap, len_data, data_n, data_m]
  refine congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) ?_ ?_) ?_) ?_
  · simp [al1]
  · apply fr_flatMap'; intro i
    simp [al1, xaC]
  · apply fr_flatMap'; intro i
    simp [al1, yaC]
  · apply fr_flatMap'; intro j
    rw [tlen_data]
    apply fr_flatMap'; intro p
    simp [al1]

lemma litL_atom (z : Lit ψ.n ψ.m) : litL (atom z) = al1 ψ (litArc z) := by
  rcases z with ⟨i | i, b⟩ <;> cases b <;> simp [litL, atom, litArc, al1, xaC, yaC]

lemma Lp1_eq : (L1 ψ).map (fun p => (al1 ψ p.1, al1 ψ p.2)) = Lp1 (dataQ ψ) := by
  unfold L1 Lp1
  simp only [List.map_append, List.map_flatMap, len_data, data_n]
  refine congrArg₂ (· ++ ·) ?_ ?_
  · apply fr_flatMap'; intro i
    simp [al1, xaC]
  · apply fr_flatMap'; intro j
    rw [tlen_data, List.map_map]
    apply fr_map'; intro p
    simp only [Function.comp, getD_data]
    rw [List.getD_eq_getElem _ _ (by simpa [lens] using p.isLt)]
    rw [List.getElem_map]; exact Prod.ext (litL_atom ψ (litAt ψ j p)).symm rfl

theorem rep1 : RepAt (Dψ ψ) .s .t (L1 ψ) (fun _ => false) (fun v => ix (Ln1 (dataQ ψ)) (nl1 ψ v))
    (enum1 ψ) (s1 (dataQ ψ)) := by
  have h := rep_asm (Dψ ψ) .s .t (L1 ψ) (fun _ => false) (nl1 ψ) (nl1_inj ψ) (Ln1 (dataQ ψ)) (nl1_mem ψ)
    (al1 ψ) (al1_inj ψ) (enum1 ψ) (enum1_nodup ψ) (enum1_complete ψ)
  have he : (enum1 ψ).map (fun _ => false) = (El1 (dataQ ψ)).map (fun _ => false) := by
    rw [← El1_eq, List.map_map]; rfl
  rw [Ea1_eq, El1_eq, Lp1_eq, he] at h
  exact h

theorem rawpre_data (φ : DNF) : rawpre (dataQ φ) = dataQ (pre φ) := by
  simp only [rawpre, dataQ, pre, List.map_append, List.map_map, List.map_cons, List.map_nil]
  refine Prod.ext rfl (Prod.ext rfl ?_)
  simp only
  congr 1
  · congr 1; funext t
    simp only [Function.comp, List.map_append, List.map_map, List.map_cons, List.map_nil]
    congr 1
    · congr 1; funext z
      rcases z with ⟨i | i, b⟩ <;> rfl

end ICR

end


open IdentifyControl IdentifyControl.ThreeCopies IdentifyControl.PathInterdiction BudgetCoreExchange
open IdentifyControl.RawEncoding in
theorem solution (φ : DNF) :
    ∃ allE : List (AE (pre φ)), (∀ e, e ∈ allE) ∧
      (∃ (ι : NV (pre φ) → ℕ) (enum : List (AE (pre φ))),
        RepAt (Dψ (pre φ)) .s .t (L1 (pre φ)) (fun _ => false) ι enum (s1 (rawpre (dataQ φ)))) ∧
      ∃ (ι : Fin 3 × NV (pre φ) → ℕ) (enum : List (Fin 3 × AE (pre φ))),
        RepAt (D2 (Dψ (pre φ)) .s .t) (0, .s) (2, .t) (L2 (Dψ (pre φ)) allE (L1 (pre φ)))
          (fun x => decide (x.1 = 2)) ι enum (st2 (s1 (rawpre (dataQ φ)))) := by
  have h1 := ICR.rep1 (pre φ)
  rw [← ICR.rawpre_data] at h1
  exact ⟨ICR.enum1 (pre φ), ICR.enum1_complete _, ⟨_, _, h1⟩, ⟨_, _, ICR.rep2 h1⟩⟩
