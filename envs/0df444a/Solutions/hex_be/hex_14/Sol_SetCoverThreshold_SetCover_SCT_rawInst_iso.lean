-- Prove2me | solution 1 for SetCoverThreshold.SetCover.SCT.rawInst_iso
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:01:00.936975+00:00
-- url     : https://prove2.me/submissions/d92d4836-c702-403c-b0fe-d1e2c567bfd3

import Definitions.hex_7e.hex_be.Def_SetCoverThreshold_SetCover_SCT_Defs
import Definitions.hex_00.hex_9d.Def_SetCoverThreshold_SetCover_Reduction
import Definitions.hex_11.hex_5c.Def_SetCoverThreshold_SetCover_Theorem44

set_option autoImplicit false

namespace SetCoverThreshold.SetCover.SCT.P_ISO

open CookPvsNP

/-! ### Transfer of covers along models -/

theorem model_iff (I : SCInstance) {α β : Type} (eI : Fin I.n ≃ α) (sI : Fin I.sets.length ≃ β)
    (mem : α → β → Prop) (hI : ∀ x i, x ∈ I.sets.get i ↔ mem (eI x) (sI i)) :
    (I.Coverable ↔ ∀ a, ∃ b, mem a b) ∧
      ∀ s : ℕ, (∃ C, I.IsCover C ∧ C.card ≤ s) ↔
        ∃ D : Finset β, (∀ a, ∃ b ∈ D, mem a b) ∧ D.card ≤ s := by
  refine ⟨?_, fun s => ?_⟩
  · constructor
    · intro h a
      obtain ⟨S, hS, hx⟩ := h (eI.symm a)
      obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hS
      exact ⟨sI i, by simpa using (hI _ i).1 hx⟩
    · intro h x
      obtain ⟨b, hb⟩ := h (eI x)
      refine ⟨I.sets.get (sI.symm b), List.get_mem _ _, ?_⟩
      exact (hI x _).2 (by simpa using hb)
  · constructor
    · rintro ⟨C, hC, hc⟩
      refine ⟨C.map sI.toEmbedding, fun a => ?_, by simpa using hc⟩
      obtain ⟨i, hi, hx⟩ := hC (eI.symm a)
      exact ⟨sI i, Finset.mem_map_of_mem _ hi, by simpa using (hI _ i).1 hx⟩
    · rintro ⟨D, hD, hc⟩
      refine ⟨D.map sI.symm.toEmbedding, fun x => ?_, by simpa using hc⟩
      obtain ⟨b, hb, hm⟩ := hD (eI x)
      exact ⟨sI.symm b, Finset.mem_map_of_mem _ hb, (hI x _).2 (by simpa using hm)⟩

theorem transfer (I J : SCInstance) {α β : Type} (eI : Fin I.n ≃ α) (sI : Fin I.sets.length ≃ β)
    (eJ : Fin J.n ≃ α) (sJ : Fin J.sets.length ≃ β) (mem : α → β → Prop)
    (hI : ∀ x i, x ∈ I.sets.get i ↔ mem (eI x) (sI i))
    (hJ : ∀ x i, x ∈ J.sets.get i ↔ mem (eJ x) (sJ i)) :
    I.n = J.n ∧ (I.Coverable ↔ J.Coverable) ∧
      ∀ s : ℕ, (∃ C, I.IsCover C ∧ C.card ≤ s) ↔ (∃ C, J.IsCover C ∧ C.card ≤ s) := by
  obtain ⟨h1, h2⟩ := model_iff I eI sI mem hI
  obtain ⟨h1', h2'⟩ := model_iff J eJ sJ mem hJ
  refine ⟨?_, h1.trans h1'.symm, fun s => (h2 s).trans (h2' s).symm⟩
  simpa using Fintype.card_congr (eI.trans eJ.symm)

/-! ### Formula counting -/

theorem count (φ : Formula5) : 3 * φ.M = 5 * φ.n := by
  classical
  have h := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin φ.M × Fin 3)))
    (t := (Finset.univ : Finset (Fin φ.n))) (f := fun cp => (φ.clause cp.1 cp.2).2)
    (fun _ _ => Finset.mem_univ _)
  simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at h
  rw [Finset.sum_congr rfl (fun v _ => φ.five v)] at h
  simp at h
  linarith

/-! ### Generic list enumerations -/

def gen {α : Type} (opts : ℕ → List α) : ℕ → List (List α)
  | 0 => [[]]
  | j + 1 => (gen opts j).flatMap fun q => (opts j).map fun x => q ++ [x]

theorem mem_gen {α : Type} (opts : ℕ → List α) (ℓ : ℕ) (x : List α) :
    x ∈ gen opts ℓ ↔ x.length = ℓ ∧ ∀ j (h : j < x.length), x[j] ∈ opts j := by
  induction ℓ generalizing x with
  | zero =>
    simp only [gen, List.mem_singleton]
    constructor
    · rintro rfl; simp
    · rintro ⟨h, -⟩; exact List.eq_nil_of_length_eq_zero h
  | succ ℓ ih =>
    simp only [gen, List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨q, hq, y, hy, rfl⟩
      obtain ⟨hl, hq⟩ := (ih q).1 hq
      refine ⟨by simp [hl], fun j hj => ?_⟩
      by_cases hjl : j < q.length
      · rw [List.getElem_append_left hjl]; exact hq j hjl
      · have : j = q.length := by simp at hj; omega
        subst this
        simp only [List.getElem_concat_length]
        rw [hl]; exact hy
    · rintro ⟨hl, hx⟩
      have hne : x ≠ [] := by rintro rfl; simp at hl
      refine ⟨x.dropLast, (ih _).2 ⟨by simp [hl], fun j hj => ?_⟩, x.getLast hne, ?_,
        List.dropLast_append_getLast hne⟩
      · rw [List.getElem_dropLast]; exact hx j (by simp at hj; omega)
      · rw [List.getLast_eq_getElem]
        have := hx (x.length - 1) (by omega)
        have e : x.length - 1 = ℓ := by omega
        simpa only [e] using this

theorem nodup_flatMap_key {α β : Type} (l : List α) (f : α → List β) (g : β → α) (hl : l.Nodup)
    (hf : ∀ a ∈ l, (f a).Nodup) (hg : ∀ a ∈ l, ∀ b ∈ f a, g b = a) : (l.flatMap f).Nodup := by
  refine List.nodup_flatMap.2 ⟨hf, ?_⟩
  refine List.Pairwise.imp_of_mem ?_ hl
  intro a b ha hb hne
  rw [Function.onFun, List.disjoint_left]
  intro y hy1 hy2
  exact hne ((hg a ha y hy1).symm.trans (hg b hb y hy2))

theorem nodup_gen {α : Type} (opts : ℕ → List α) (h : ∀ j, (opts j).Nodup) (ℓ : ℕ) :
    (gen opts ℓ).Nodup := by
  induction ℓ with
  | zero => simp [gen]
  | succ ℓ ih =>
    refine nodup_flatMap_key _ _ List.dropLast ih (fun q _ => ?_) (fun q _ b hb => ?_)
    · exact (h ℓ).map (fun a b hab => by simpa using hab)
    · obtain ⟨y, -, rfl⟩ := List.mem_map.1 hb
      simp

theorem rsList_eq (M ℓ : ℕ) : rsList M ℓ = gen (fun _ => cpPairs M) ℓ := by
  induction ℓ with
  | zero => rfl
  | succ ℓ ih => simp only [rsList, gen, ih]

theorem qList_eq (M nv : ℕ) (code : ℕ → ℕ → Bool) (i ℓ : ℕ) :
    qList M nv code i ℓ = gen (qOpts M nv code i) ℓ := by
  induction ℓ with
  | zero => rfl
  | succ ℓ ih => simp only [qList, gen, ih]

theorem mem_cpPairs (M : ℕ) (x : ℕ × ℕ) : x ∈ cpPairs M ↔ x.1 < M ∧ x.2 < 3 := by
  obtain ⟨a, b⟩ := x
  simp [cpPairs]

theorem nodup_cpPairs (M : ℕ) : (cpPairs M).Nodup := by
  refine nodup_flatMap_key _ _ Prod.fst List.nodup_range (fun c _ => ?_) (fun c _ b hb => ?_)
  · exact List.nodup_range.map (fun a b hab => by simpa using hab)
  · obtain ⟨y, -, rfl⟩ := List.mem_map.1 hb; rfl

theorem mem_aList (cl : List (List (Bool × ℕ))) (q : List (Bool × ℕ)) (a : List (List Bool)) :
    a ∈ aList cl q ↔ List.Forall₂ (fun b x => b ∈ aOpts cl x) a q := by
  induction q generalizing a with
  | nil =>
    simp only [aList, List.mem_singleton]
    constructor
    · rintro rfl; exact List.Forall₂.nil
    · intro h; cases h; rfl
  | cons x q ih =>
    simp only [aList, List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨b, hb, a', ha', rfl⟩
      exact List.Forall₂.cons hb ((ih a').1 ha')
    · intro h
      cases h with
      | cons hb ht => exact ⟨_, hb, _, (ih _).2 ht, rfl⟩

theorem nodup_aOpts (cl : List (List (Bool × ℕ))) (x : Bool × ℕ) : (aOpts cl x).Nodup := by
  obtain ⟨b, c⟩ := x
  cases b
  · simp [aOpts]
  · exact List.Nodup.filter _ (by decide)

theorem nodup_aList (cl : List (List (Bool × ℕ))) (q : List (Bool × ℕ)) : (aList cl q).Nodup := by
  induction q with
  | nil => simp [aList]
  | cons x q ih =>
    refine nodup_flatMap_key _ _ (fun a => a.headD []) (nodup_aOpts cl x) (fun b _ => ?_)
      (fun b _ y hy => ?_)
    · exact ih.map (fun a b hab => by simpa using hab)
    · obtain ⟨a, -, rfl⟩ := List.mem_map.1 hy; rfl


/-! ### Labels -/

theorem labelRaw_ofFn (ℓ : ℕ) (f : Fin ℓ → Bool) :
    labelRaw (List.ofFn f) = ∑ j : Fin ℓ, (if f j then 1 else 0) * 2 ^ (j : ℕ) := by
  induction ℓ with
  | zero => simp [labelRaw]
  | succ ℓ ih =>
    rw [List.ofFn_succ, labelRaw, ih, Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => by ring

theorem labelEquiv_val (ℓ : ℕ) (f : Fin ℓ → Bool) :
    ((labelEquiv ℓ f : Fin (2 ^ ℓ)) : ℕ) = labelRaw (List.ofFn f) := by
  rw [labelRaw_ofFn]
  simp only [labelEquiv, Equiv.trans_apply, finFunctionFinEquiv_apply, Equiv.piCongrRight_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  show ((finTwoEquiv.symm (f j) : Fin 2) : ℕ) * _ = _
  cases f j <;> rfl

/-! ### The formula as a raw CNF -/

variable (φ : Formula5)

theorem cl_length : φ.toCNF.length = φ.M := by simp [Formula5.toCNF]

theorem litAt_toCNF (c : Fin φ.M) (p : Fin 3) :
    litAt φ.toCNF c p = ((φ.clause c p).1, ((φ.clause c p).2 : ℕ)) := by
  simp [litAt, Formula5.toCNF, List.getD_eq_getElem?_getD]
  fin_cases p <;> rfl

theorem n_pos : 0 < φ.n := by have := count φ; have := φ.M_pos; omega

theorem nv_eq : 3 * φ.toCNF.length / 5 = φ.n := by
  rw [cl_length]; have := count φ; omega

/-! ### Points -/

variable {ℓ : ℕ}

def encR (r : φ.RandomString ℓ) : List (ℕ × ℕ) := List.ofFn fun j => ((r j).1.val, (r j).2.val)

theorem encR_length (r : φ.RandomString ℓ) : (encR φ r).length = ℓ := by simp [encR]

theorem encR_inj : Function.Injective (encR φ (ℓ := ℓ)) := by
  intro r r' h
  funext j
  have := congrArg (fun l => l[j.val]?) h
  simp only [encR, List.getElem?_ofFn] at this
  simp at this
  exact Prod.ext (Fin.ext this.1) (Fin.ext this.2)

theorem encR_mem (r : φ.RandomString ℓ) : encR φ r ∈ rsList φ.toCNF.length ℓ := by
  rw [rsList_eq, mem_gen]
  refine ⟨encR_length φ r, fun j hj => ?_⟩
  rw [mem_cpPairs, cl_length]
  simp [encR]

theorem encR_surj (x : List (ℕ × ℕ)) (hx : x ∈ rsList φ.toCNF.length ℓ) :
    ∃ r : φ.RandomString ℓ, encR φ r = x := by
  rw [rsList_eq, mem_gen] at hx
  obtain ⟨hl, hx⟩ := hx
  have hb : ∀ j : Fin ℓ, x[j.val].1 < φ.M ∧ x[j.val].2 < 3 := fun j => by
    have := hx j (by omega); rw [mem_cpPairs, cl_length] at this; exact this
  refine ⟨fun j => (⟨x[j.val].1, (hb j).1⟩, ⟨x[j.val].2, (hb j).2⟩), ?_⟩
  apply List.ext_getElem (by simp [encR, hl])
  intro j h1 h2
  simp [encR]

variable {m : ℕ}

def encPt (x : φ.Point ℓ m) : List (ℕ × ℕ) × ℕ := (encR φ x.1, x.2.val)

theorem mem_rawPts (m : ℕ) (pt : List (ℕ × ℕ) × ℕ) :
    pt ∈ rawPts φ.toCNF ℓ m ↔ pt.1 ∈ rsList φ.toCNF.length ℓ ∧ pt.2 < m := by
  obtain ⟨r, b⟩ := pt
  simp only [rawPts, List.mem_flatMap, List.mem_map, List.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨r', hr', b', hb', rfl, rfl⟩; exact ⟨hr', hb'⟩
  · rintro ⟨hr, hb⟩; exact ⟨r, hr, b, hb, rfl, rfl⟩

theorem nodup_rawPts (m : ℕ) : (rawPts φ.toCNF ℓ m).Nodup := by
  refine nodup_flatMap_key _ _ Prod.fst ?_ (fun r _ => ?_) (fun r _ b hb => ?_)
  · rw [rsList_eq]; exact nodup_gen _ (fun _ => nodup_cpPairs _) ℓ
  · exact List.nodup_range.map (fun a b hab => by simpa using hab)
  · obtain ⟨y, -, rfl⟩ := List.mem_map.1 hb; rfl


/-! ### Generic facts on the set enumeration -/

theorem mem_qOpts (M nv : ℕ) (code : ℕ → ℕ → Bool) (i j : ℕ) (x : Bool × ℕ) :
    x ∈ qOpts M nv code i j ↔ x.1 = code i j ∧ x.2 < (if code i j then M else nv) := by
  obtain ⟨b, c⟩ := x
  unfold qOpts
  cases h : code i j <;> simp [eq_comm] <;> exact and_comm

theorem mem_setList (cl : List (List (Bool × ℕ))) (ℓ k : ℕ) (code : ℕ → ℕ → Bool)
    (s : ℕ × List (Bool × ℕ) × List (List Bool)) :
    s ∈ setList cl ℓ k code ↔ s.1 < k ∧ s.2.1 ∈ qList cl.length (3 * cl.length / 5) code s.1 ℓ ∧
      s.2.2 ∈ aList cl s.2.1 := by
  obtain ⟨i, q, a⟩ := s
  simp only [setList, List.mem_flatMap, List.mem_map, List.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨i', hi', q', hq', a', ha', rfl, rfl, rfl⟩; exact ⟨hi', hq', ha'⟩
  · rintro ⟨hi, hq, ha⟩; exact ⟨i, hi, q, hq, a, ha, rfl, rfl, rfl⟩

theorem nodup_setList (cl : List (List (Bool × ℕ))) (ℓ k : ℕ) (code : ℕ → ℕ → Bool) :
    (setList cl ℓ k code).Nodup := by
  refine nodup_flatMap_key _ _ Prod.fst List.nodup_range (fun i _ => ?_) (fun i _ b hb => ?_)
  · refine nodup_flatMap_key _ _ (fun s => s.2.1) ?_ (fun q _ => ?_) (fun q _ b hb => ?_)
    · rw [qList_eq]
      refine nodup_gen _ (fun j => ?_) ℓ
      unfold qOpts
      split
      · exact List.nodup_range.map (fun a b hab => by simpa using hab)
      · exact List.nodup_range.map (fun a b hab => by simpa using hab)
    · exact (nodup_aList cl q).map (fun a b hab => by simpa using hab)
    · obtain ⟨y, -, rfl⟩ := List.mem_map.1 hb; rfl
  · obtain ⟨q, -, hb⟩ := List.mem_flatMap.1 hb
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 hb; rfl

theorem forall₂_ofFn {α β : Type} (R : α → β → Prop) : ∀ (n : ℕ) (f : Fin n → α) (g : Fin n → β),
    List.Forall₂ R (List.ofFn f) (List.ofFn g) ↔ ∀ j, R (f j) (g j)
  | 0, f, g => by simp
  | n + 1, f, g => by
    rw [List.ofFn_succ, List.ofFn_succ, List.forall₂_cons, forall₂_ofFn R n, Fin.forall_fin_succ]

theorem bits3_ofFn (b : Fin 3 → Bool) : List.ofFn b ∈ bits3 := by
  revert b; decide

theorem len_aOpts (cl : List (List (Bool × ℕ))) (x : Bool × ℕ) (b : List Bool)
    (h : b ∈ aOpts cl x) : b.length = 3 := by
  obtain ⟨c, v⟩ := x
  cases c
  · simp only [aOpts, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> rfl
  · simp only [aOpts, List.mem_filter] at h
    have := h.1
    revert this; generalize b = b; revert b; decide

/-! ### Set indices -/

variable (k t : ℕ)

def tc : Fin k → Fin ℓ → Bool := fun i j => hcodeRaw t i j

def encQC : φ.QCoord → Bool × ℕ
  | Sum.inl c => (true, c.val)
  | Sum.inr v => (false, v.val)

theorem encQC_inj : Function.Injective (encQC φ) := by
  rintro (c | v) (c' | v') h <;> simp_all [encQC, Fin.ext_iff]

def encQ (q : Fin ℓ → φ.QCoord) : List (Bool × ℕ) := List.ofFn fun j => encQC φ (q j)

def encA (a : Fin ℓ → Fin 3 → Bool) : List (List Bool) := List.ofFn fun j => List.ofFn (a j)

theorem encQ_inj : Function.Injective (encQ φ (ℓ := ℓ)) := by
  intro q q' h
  have := List.ofFn_injective h
  funext j; exact encQC_inj φ (congrFun this j)

theorem encA_inj : Function.Injective (encA (ℓ := ℓ)) := by
  intro a a' h
  have := List.ofFn_injective h
  funext j; exact List.ofFn_injective (congrFun this j)

def encS (x : φ.SetIdx (tc (ℓ := ℓ) k t)) : ℕ × List (Bool × ℕ) × List (List Bool) :=
  (x.1.val, encQ φ x.2.1.1, encA x.2.2.1)

theorem encS_inj : Function.Injective (encS φ (ℓ := ℓ) k t) := by
  rintro ⟨i, ⟨q, hq⟩, ⟨a, ha⟩⟩ ⟨i', ⟨q', hq'⟩, ⟨a', ha'⟩⟩ h
  simp only [encS, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  have hi : i = i' := Fin.ext h1
  subst hi
  have hq2 : q = q' := encQ_inj φ h2
  subst hq2
  have ha2 : a = a' := encA_inj h3
  subst ha2
  rfl

theorem encS_mem (x : φ.SetIdx (tc (ℓ := ℓ) k t)) :
    encS φ k t x ∈ setList φ.toCNF ℓ k (hcodeRaw t) := by
  obtain ⟨i, ⟨q, hq⟩, ⟨a, ha⟩⟩ := x
  rw [mem_setList]
  refine ⟨i.2, ?_, ?_⟩
  · simp only [encS]
    rw [qList_eq, mem_gen]
    refine ⟨by simp [encQ], fun j hj => ?_⟩
    have hj' : j < ℓ := by simpa [encQ] using hj
    simp only [encQ, List.getElem_ofFn]
    rw [mem_qOpts, nv_eq]
    have hqj := hq ⟨j, hj'⟩
    simp only [tc] at hqj
    rcases hc : q ⟨j, hj'⟩ with c | v <;> rw [hc] at hqj <;> simp at hqj
    · simp [encQC, hqj, cl_length]
    · simp [encQC, hqj]
  · simp only [encS]
    rw [mem_aList, encA, encQ, forall₂_ofFn]
    intro j
    have haj : φ.CoordCanonical (q j) (a j) := ha j
    rcases hc : q j with c | v <;> rw [hc] at haj
    · simp only [encQC, aOpts, List.mem_filter]
      refine ⟨bits3_ofFn _, ?_⟩
      obtain ⟨p, hp⟩ := haj
      simp only [satRaw, List.any_eq_true, List.mem_range, beq_iff_eq]
      refine ⟨p.val, p.2, ?_⟩
      rw [litAt_toCNF φ c p]
      rw [← hp]
      simp only [List.getD_eq_getElem?_getD]
      fin_cases p <;> rfl
    · obtain ⟨h1, h2⟩ := haj
      simp only [encQC, aOpts, List.mem_cons, List.not_mem_nil, or_false]
      rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ]
      have e1 : a j (Fin.succ 0) = false := h1
      have e2 : a j (Fin.succ (Fin.succ 0)) = false := h2
      simp only [List.ofFn_zero, e1, e2]
      cases a j 0 <;> simp

def decQC (x : Bool × ℕ) : φ.QCoord :=
  if x.1 then Sum.inl ⟨x.2 % φ.M, Nat.mod_lt _ φ.M_pos⟩ else Sum.inr ⟨x.2 % φ.n, Nat.mod_lt _ (n_pos φ)⟩

theorem encS_surj (s : ℕ × List (Bool × ℕ) × List (List Bool))
    (hs : s ∈ setList φ.toCNF ℓ k (hcodeRaw t)) : ∃ x : φ.SetIdx (tc (ℓ := ℓ) k t), encS φ k t x = s := by
  obtain ⟨i, q, a⟩ := s
  rw [mem_setList] at hs
  obtain ⟨hi, hq, ha⟩ := hs
  simp only at hi hq ha
  rw [qList_eq, mem_gen] at hq
  obtain ⟨hql, hqj⟩ := hq
  rw [mem_aList] at ha
  have hal : a.length = q.length := ha.length_eq
  have haj : ∀ j (h1 : j < a.length) (h2 : j < q.length), a[j] ∈ aOpts φ.toCNF q[j] := by
    intro j h1 h2
    exact (List.forall₂_iff_get.1 ha).2 j h1 h2
  have hqj' : ∀ j (h : j < q.length), q[j].1 = hcodeRaw t i j ∧
      q[j].2 < (if hcodeRaw t i j then φ.M else φ.n) := by
    intro j h
    have := hqj j h
    rw [mem_qOpts, nv_eq, cl_length] at this
    exact this
  let q' : Fin ℓ → φ.QCoord := fun j => decQC φ (q[j.val]'(by omega))
  let a' : Fin ℓ → Fin 3 → Bool := fun j p => (a[j.val]'(by omega)).getD p false
  have hq' : ∀ j, (q' j).isLeft = tc k t ⟨i, hi⟩ j := by
    intro j
    simp only [q', decQC, tc]
    rw [← (hqj' j (by omega)).1]
    split <;> simp_all
  have ha' : ∀ j, φ.CoordCanonical (q' j) (a' j) := by
    intro j
    have hb := haj j (by omega) (by omega)
    obtain ⟨h1, h2⟩ := hqj' j (by omega)
    simp only [q', decQC]
    rcases hx : q[j.val] with ⟨b, c⟩
    rw [hx] at hb h1 h2
    cases b
    · simp only [Bool.false_eq_true, if_false]
      simp only [aOpts, List.mem_cons, List.not_mem_nil, or_false] at hb
      simp only [Formula5.CoordCanonical, a']
      rcases hb with hb | hb <;> simp [hb]
    · simp only [if_true]
      simp only [← h1, if_true] at h2
      simp only [aOpts, List.mem_filter, satRaw, List.any_eq_true, List.mem_range, beq_iff_eq] at hb
      obtain ⟨-, p, hp, hpe⟩ := hb
      simp only [Formula5.CoordCanonical, Formula5.ClauseSatBy, a']
      refine ⟨⟨p, hp⟩, ?_⟩
      have e : (⟨c % φ.M, Nat.mod_lt _ φ.M_pos⟩ : Fin φ.M) = ⟨c, h2⟩ := Fin.ext (Nat.mod_eq_of_lt h2)
      rw [e]
      show a[j.val].getD p false = _
      rw [hpe, litAt_toCNF φ ⟨c, h2⟩ ⟨p, hp⟩]
  refine ⟨⟨⟨i, hi⟩, ⟨q', hq'⟩, ⟨a', ha'⟩⟩, ?_⟩
  show (i, encQ φ q', encA a') = (i, q, a)
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · show encQ φ q' = q
    apply List.ext_getElem (by simp [encQ, hql])
    intro j h1 h2
    simp only [encQ, List.getElem_ofFn, q', decQC]
    obtain ⟨e1, e2⟩ := hqj' j h2
    rcases hx : q[j] with ⟨b, c⟩
    rw [hx] at e1 e2
    cases b <;> simp_all [encQC, Nat.mod_eq_of_lt]
  · show encA a' = a
    apply List.ext_getElem (by simp [encA, hql, hal])
    intro j h1 h2
    simp only [encA, List.getElem_ofFn, a']
    have hl3 := len_aOpts _ _ _ (haj j h2 (by omega))
    apply List.ext_getElem (by simp [hl3])
    intro p hp1 hp2
    simp only [List.getElem_ofFn]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp2]; rfl


/-! ### Points: bijectivity -/

theorem encPt_inj : Function.Injective (encPt φ (ℓ := ℓ) (m := m)) := by
  rintro ⟨r, b⟩ ⟨r', b'⟩ h
  simp only [encPt, Prod.mk.injEq] at h
  rw [encR_inj φ h.1, Fin.ext h.2]

theorem encPt_mem (x : φ.Point ℓ m) : encPt φ x ∈ rawPts φ.toCNF ℓ m :=
  (mem_rawPts φ m _).2 ⟨encR_mem φ x.1, x.2.2⟩

theorem encPt_surj (z : List (ℕ × ℕ) × ℕ) (hz : z ∈ rawPts φ.toCNF ℓ m) :
    ∃ x : φ.Point ℓ m, encPt φ x = z := by
  obtain ⟨h1, h2⟩ := (mem_rawPts φ m z).1 hz
  obtain ⟨r, hr⟩ := encR_surj φ z.1 h1
  exact ⟨(r, ⟨z.2, h2⟩), by simp [encPt, hr]⟩

theorem exists_equiv {γ δ : Type} [DecidableEq γ] (l : List γ) (hl : l.Nodup) (g : δ → γ)
    (hg : Function.Injective g) (hm : ∀ y, g y ∈ l) (hs : ∀ z ∈ l, ∃ y, g y = z) :
    ∃ e : Fin l.length ≃ δ, ∀ x, g (e x) = l.get x := by
  let G : δ → {z // z ∈ l} := fun y => ⟨g y, hm y⟩
  have hG : Function.Bijective G :=
    ⟨fun a b h => hg (congrArg Subtype.val h), fun z => by
      obtain ⟨y, hy⟩ := hs z.1 z.2; exact ⟨y, Subtype.ext hy⟩⟩
  refine ⟨(List.Nodup.getEquiv l hl).trans (Equiv.ofBijective G hG).symm, fun x => ?_⟩
  have := (Equiv.ofBijective G hG).apply_symm_apply (List.Nodup.getEquiv l hl x)
  exact congrArg Subtype.val this

/-! ### Membership -/

theorem qRaw_enc (r : φ.RandomString ℓ) (i : Fin k) :
    qRaw φ.toCNF (hcodeRaw t) i (encR φ r) = encQ φ (φ.question (tc k t) r i) := by
  apply List.ext_getElem (by simp [qRaw, encQ, encR_length])
  intro j h1 h2
  have hj : j < ℓ := by simpa [encQ] using h2
  simp only [qRaw, encQ, List.getElem_map, List.getElem_range, List.getElem_ofFn]
  have e : (encR φ r).getD j (0, 0) = ((r ⟨j, hj⟩).1.val, (r ⟨j, hj⟩).2.val) := by
    simp [encR, List.getD_eq_getElem?_getD, hj]
  rw [e]
  simp only [Formula5.question, tc]
  by_cases hc : hcodeRaw t i j = true
  · simp [hc, encQC]
  · simp [hc, encQC, litAt_toCNF, Formula5.var]

theorem indRaw_enc (r : φ.RandomString ℓ) (i : Fin k) (a : Fin ℓ → Fin 3 → Bool) :
    indRaw (hcodeRaw t) i (encR φ r) (encA a) =
      List.ofFn (φ.inducedAssignment (tc k t) r i a) := by
  apply List.ext_getElem (by simp [indRaw, encR_length])
  intro j h1 h2
  have hj : j < ℓ := by simpa using h2
  simp only [indRaw, List.getElem_map, List.getElem_range, List.getElem_ofFn]
  have e : (encR φ r).getD j (0, 0) = ((r ⟨j, hj⟩).1.val, (r ⟨j, hj⟩).2.val) := by
    simp [encR, List.getD_eq_getElem?_getD, hj]
  have e2 : (encA a).getD j [] = List.ofFn (a ⟨j, hj⟩) := by
    simp [encA, List.getD_eq_getElem?_getD, hj]
  rw [e, e2]
  simp only [Formula5.inducedAssignment, tc]
  by_cases hc : hcodeRaw t i j = true
  · simp only [hc, if_true]
    rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
    simp
  · simp [hc, List.getD_eq_getElem?_getD]

theorem tab_lookup {m' L k' d : ℕ} (P : PartitionSystem m' L k' d) (b : Fin m') (j : Fin L) :
    ((tableNat P).getD b []).getD j 0 = (P.part b j).val := by
  simp [tableNat, PartitionSystem.table, List.getD_eq_getElem?_getD]

theorem mem_enc {m' d : ℕ} (P : PartitionSystem m' (2 ^ ℓ) k d) (x : φ.Point ℓ m')
    (s : φ.SetIdx (tc (ℓ := ℓ) k t)) :
    memRaw φ.toCNF (hcodeRaw t) (tableNat P) (encPt φ x) (encS φ k t s) = true ↔
      x ∈ φ.scSet (tc k t) (fun _ => P) s := by
  obtain ⟨r, b⟩ := x
  obtain ⟨i, ⟨q, hq⟩, ⟨a, ha⟩⟩ := s
  have h1 := qRaw_enc φ k t r i
  have h2 := indRaw_enc φ k t r i a
  simp only [memRaw, encPt, encS, Bool.and_eq_true, Formula5.scSet,
    Finset.mem_filter, Finset.mem_univ, true_and]
  simp only [h1, h2, ← labelEquiv_val, tab_lookup, decide_eq_true_eq]
  refine and_congr ⟨fun h => encQ_inj φ h, fun h => by rw [h]⟩ ?_
  exact Fin.val_inj

end SetCoverThreshold.SetCover.SCT.P_ISO

namespace SetCoverThreshold.SetCover.SCT.P_ISO

theorem rawSets_mem (φ : Formula5) (ℓ k m' t : ℕ) (T : List (List ℕ))
    (x : Fin (rawInst φ.toCNF ℓ k (hcodeRaw t) T m').n)
    (i : Fin (rawInst φ.toCNF ℓ k (hcodeRaw t) T m').sets.length) (h) :
    x ∈ (rawInst φ.toCNF ℓ k (hcodeRaw t) T m').sets.get i ↔
      memRaw φ.toCNF (hcodeRaw t) T ((rawPts φ.toCNF ℓ m').get x)
        ((setList φ.toCNF ℓ k (hcodeRaw t)).get ⟨i.val, h⟩) = true := by
  rw [List.get_eq_getElem]
  simp only [rawInst, List.getElem_map]
  exact Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))

theorem iso (φ : Formula5) (ℓ k m' d t : ℕ) (P : PartitionSystem m' (2 ^ ℓ) k d) :
    (rawInst φ.toCNF ℓ k (hcodeRaw t) (tableNat P) m').n =
        (scInst φ (fun (i : Fin k) (j : Fin ℓ) => hcodeRaw t i j) (fun _ => P)).n ∧
      ((rawInst φ.toCNF ℓ k (hcodeRaw t) (tableNat P) m').Coverable ↔
        (scInst φ (fun (i : Fin k) (j : Fin ℓ) => hcodeRaw t i j) (fun _ => P)).Coverable) ∧
      ∀ s : ℕ, (∃ C, (rawInst φ.toCNF ℓ k (hcodeRaw t) (tableNat P) m').IsCover C ∧ C.card ≤ s) ↔
        (∃ C, (scInst φ (fun (i : Fin k) (j : Fin ℓ) => hcodeRaw t i j) (fun _ => P)).IsCover C ∧
          C.card ≤ s) := by
  classical
  obtain ⟨e1, he1⟩ := exists_equiv (rawPts φ.toCNF ℓ m') (nodup_rawPts φ m')
    (encPt φ (ℓ := ℓ) (m := m')) (encPt_inj φ) (encPt_mem φ) (encPt_surj φ)
  obtain ⟨e2, he2⟩ := exists_equiv (setList φ.toCNF ℓ k (hcodeRaw t)) (nodup_setList _ _ _ _)
    (encS φ (ℓ := ℓ) k t) (encS_inj φ k t) (encS_mem φ k t) (encS_surj φ k t)
  have hlen : (rawInst φ.toCNF ℓ k (hcodeRaw t) (tableNat P) m').sets.length =
      (setList φ.toCNF ℓ k (hcodeRaw t)).length := by simp [rawInst]
  refine transfer _ _ e1 ((finCongr hlen).trans e2) (Fintype.equivFin _).symm
    ((finCongr List.length_ofFn).trans (Fintype.equivFin _).symm)
    (fun y s => y ∈ φ.scSet (tc k t) (fun _ => P) s) ?_ ?_
  · intro x i
    rw [rawSets_mem φ ℓ k m' t (tableNat P) x i (by omega), ← mem_enc φ k t P]
    simp only [Equiv.trans_apply, finCongr_apply, he2]
    rw [← he1 x]
    rfl
  · intro x i
    simp only [scInst, List.get_eq_getElem, List.getElem_ofFn, Finset.mem_map_equiv]
    rfl

end SetCoverThreshold.SetCover.SCT.P_ISO

open CookPvsNP in
theorem SetCoverThreshold.SetCover.SCT.formula5_count_pf (φ : Formula5) : 3 * φ.M = 5 * φ.n :=
  SetCoverThreshold.SetCover.SCT.P_ISO.count φ

open CookPvsNP in
theorem SetCoverThreshold.SetCover.SCT.rawInst_iso_pf (φ : Formula5) (ℓ k m' d t : ℕ)
    (P : PartitionSystem m' (2 ^ ℓ) k d) :
    (rawInst φ.toCNF ℓ k (hcodeRaw t) (tableNat P) m').n =
        (scInst φ (fun (i : Fin k) (j : Fin ℓ) => hcodeRaw t i j) (fun _ => P)).n ∧
      ((rawInst φ.toCNF ℓ k (hcodeRaw t) (tableNat P) m').Coverable ↔
        (scInst φ (fun (i : Fin k) (j : Fin ℓ) => hcodeRaw t i j) (fun _ => P)).Coverable) ∧
      ∀ s : ℕ, (∃ C, (rawInst φ.toCNF ℓ k (hcodeRaw t) (tableNat P) m').IsCover C ∧ C.card ≤ s) ↔
        (∃ C, (scInst φ (fun (i : Fin k) (j : Fin ℓ) => hcodeRaw t i j) (fun _ => P)).IsCover C ∧
          C.card ≤ s) :=
  SetCoverThreshold.SetCover.SCT.P_ISO.iso φ ℓ k m' d t P


open CookPvsNP SetCoverThreshold.SetCover SetCoverThreshold.SetCover.SCT in
theorem solution (φ : Formula5) (ℓ k m' d t : ℕ) (P : PartitionSystem m' (2 ^ ℓ) k d) :
    (rawInst φ.toCNF ℓ k (hcodeRaw t) (tableNat P) m').n =
        (scInst φ (fun (i : Fin k) (j : Fin ℓ) => hcodeRaw t i j) (fun _ => P)).n ∧
      ((rawInst φ.toCNF ℓ k (hcodeRaw t) (tableNat P) m').Coverable ↔
        (scInst φ (fun (i : Fin k) (j : Fin ℓ) => hcodeRaw t i j) (fun _ => P)).Coverable) ∧
      ∀ s : ℕ, (∃ C, (rawInst φ.toCNF ℓ k (hcodeRaw t) (tableNat P) m').IsCover C ∧ C.card ≤ s) ↔
        (∃ C, (scInst φ (fun (i : Fin k) (j : Fin ℓ) => hcodeRaw t i j) (fun _ => P)).IsCover C ∧
          C.card ≤ s) := by
  apply SetCoverThreshold.SetCover.SCT.rawInst_iso_pf <;> assumption
