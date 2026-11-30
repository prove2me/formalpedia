-- Prove2me | solution 1 for PvsNP.PortWalkCatalog.card_small_reversible_walk_unions
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-11-27T14:03:27.0749+00:00
-- url     : https://prove2.me/submissions/b0d4c94f-567e-40ef-ad89-85fd26476dde

import Mathlib

set_option autoImplicit false

namespace WalkSchedule

variable {V Port : Type} [DecidableEq V]

abbrev Walk (V Port : Type) := V × List Port
abbrev Directive (Port : Type) := Option (Option Port)

def trace (step : V → Port → V) (v : V) : List Port → Finset V
  | [] => {v}
  | p :: ps => insert v (trace step (step v p) ps)

def cover (step : V → Port → V) : List (Walk V Port) → Finset V
  | [] => ∅
  | (v, ps) :: ws => trace step v ps ∪ cover step ws

def commands : List (Walk V Port) → List (Directive Port)
  | [] => []
  | (_, ps) :: ws =>
      ps.map (some ∘ some) ++
        if ws.isEmpty then [none] else some none :: commands ws

def walkCost : List (Walk V Port) → ℕ
  | [] => 0
  | (_, ps) :: ws => ps.length + 1 + walkCost ws

def decodeFrom (step : V → Port → V) (v : V) (roots : List V) :
    List (Directive Port) → Finset V
  | [] => {v}
  | none :: _ => {v}
  | some none :: code => insert v
      (match roots with
       | [] => ∅
       | w :: ws => decodeFrom step w ws code)
  | some (some p) :: code => insert v (decodeFrom step (step v p) roots code)

def decode (step : V → Port → V) (roots : List V) (code : List (Directive Port)) : Finset V :=
  match roots with
  | [] => ∅
  | v :: vs => decodeFrom step v vs code

omit [DecidableEq V] in
theorem commands_length (ws : List (Walk V Port)) : (commands ws).length = walkCost ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    rcases w with ⟨v, ps⟩
    cases ws with
    | nil => simp [commands,walkCost]
    | cons w ws =>
      rw [commands,walkCost]
      simp only [List.isEmpty_cons,Bool.false_eq_true,if_false,List.length_append,
        List.length_map,List.length_cons]
      omega

private theorem decode_stop (step : V → Port → V) (v : V)
    (roots : List V) (ps : List Port) (code : List (Directive Port)) :
    decodeFrom step v roots (ps.map (some ∘ some) ++ none :: code) = trace step v ps := by
  induction ps generalizing v with
  | nil => simp [decodeFrom,trace]
  | cons p ps ih => simp [decodeFrom,trace,ih]

private theorem decode_switch (step : V → Port → V) (v w : V)
    (roots : List V) (ps : List Port) (code : List (Directive Port)) :
    decodeFrom step v (w :: roots) (ps.map (some ∘ some) ++ some none :: code) =
      trace step v ps ∪ decodeFrom step w roots code := by
  induction ps generalizing v with
  | nil => simp [decodeFrom,trace,Finset.singleton_union]
  | cons p ps ih => simp [decodeFrom,trace,ih,Finset.insert_union]

theorem decode_commands (step : V → Port → V) (ws : List (Walk V Port))
    (nonempty : ws ≠ []) (extraRoots : List V) (extraCode : List (Directive Port)) :
    decode step (ws.map Prod.fst ++ extraRoots) (commands ws ++ extraCode) =
      cover step ws := by
  induction ws with
  | nil => contradiction
  | cons w ws ih =>
    rcases w with ⟨v, ps⟩
    cases ws with
    | nil => simp [decode,commands,cover,decode_stop,List.append_assoc]
    | cons w ws =>
      rcases w with ⟨u, qs⟩
      have h := ih (by simp)
      rw [show cover step ((v,ps) :: (u,qs) :: ws) =
          trace step v ps ∪ cover step ((u,qs) :: ws) from rfl]
      rw [← h]
      simp only [List.map_cons,List.cons_append,commands,List.isEmpty_cons,
        Bool.false_eq_true,if_false,decode,List.append_assoc]
      rw [decode_switch]

private theorem lengthened {A : Type} (x : A) (l : List A) {n : ℕ}
    (bound : l.length ≤ n) :
    ∃ f : Fin n → A, List.ofFn f = l ++ List.replicate (n-l.length) x := by
  let long := l ++ List.replicate (n-l.length) x
  have len : long.length = n := by simp [long,Nat.add_sub_of_le bound]
  refine ⟨fun i => long.get (Fin.cast len.symm i),?_⟩
  apply List.ext_getElem
  · simp [len,long]
  · intro i hi hj
    simp [long]

/-- A family of sets, each covered exactly by at most t port walks with
total cost at most ell, has at most |V|^t (|Port|+2)^ell members. Cost is
the number of port traversals plus one instruction per walk. -/
theorem card_cover_catalog [Fintype V] [Fintype Port] [Nonempty V]
    (step : V → Port → V) (catalog : Finset (Finset V)) (t ell : ℕ)
    (witness : ∀ S ∈ catalog, ∃ ws : List (Walk V Port),
      ws ≠ [] ∧ ws.length ≤ t ∧ walkCost ws ≤ ell ∧ cover step ws = S) :
    catalog.card ≤ Fintype.card V ^ t * (Fintype.card Port + 2) ^ ell := by
  classical
  let view := fun k : (Fin t → V) × (Fin ell → Directive Port) =>
    decode step (List.ofFn k.1) (List.ofFn k.2)
  have sub : catalog ⊆ Finset.univ.image view := by
    intro S mem
    obtain ⟨ws, ne, rootBound, costBound, hS⟩ := witness S mem
    obtain ⟨roots, hroots⟩ := lengthened (Classical.choice (inferInstance : Nonempty V))
      (ws.map Prod.fst) (by simpa using rootBound)
    obtain ⟨code, hcode⟩ := lengthened none (commands ws)
      (by simpa [commands_length] using costBound)
    apply Finset.mem_image.mpr
    exact ⟨(roots,code),Finset.mem_univ _,by
      simpa only [view,hroots,hcode,hS] using
        decode_commands step ws ne
          (List.replicate (t - (ws.map Prod.fst).length) (Classical.choice inferInstance))
          (List.replicate (ell - (commands ws).length) none)⟩
  calc
    catalog.card ≤ (Finset.univ.image view).card := Finset.card_le_card sub
    _ ≤ (Finset.univ : Finset ((Fin t → V) × (Fin ell → Directive Port))).card :=
      Finset.card_image_le
    _ = _ := by simp [Directive,Fintype.card_prod]

private theorem start_mem_trace (step : V → Port → V) (v : V) (ps : List Port) :
    v ∈ trace step v ps := by cases ps <;> simp [trace]

private theorem trace_detour (step : V → Port → V) (v : V) (p q : Port)
    (back : step (step v p) q = v) (ps : List Port) :
    trace step v (p :: q :: ps) = insert (step v p) (trace step v ps) := by
  rw [trace,trace,back,Finset.insert_comm,Finset.insert_eq_of_mem (start_mem_trace step v ps)]

private theorem extend_trace (step : V → Port → V) (root : V) (ps : List Port)
    (v : V) (p q : Port) (back : step (step v p) q = v)
    (mem : v ∈ trace step root ps) :
    ∃ qs, qs.length = ps.length + 2 ∧
      trace step root qs = insert (step v p) (trace step root ps) := by
  induction ps generalizing root with
  | nil =>
    have same : v = root := by simpa [trace] using mem
    subst root
    exact ⟨[p,q],rfl,trace_detour step v p q back []⟩
  | cons a as ih =>
    rw [trace,Finset.mem_insert] at mem
    rcases mem with same | mem
    · subst root
      exact ⟨p :: q :: a :: as,by simp,trace_detour step v p q back (a :: as)⟩
    · obtain ⟨qs,len,eq⟩ := ih (step root a) mem
      refine ⟨a :: qs,by simp [len],?_⟩
      rw [trace,eq,trace,Finset.insert_comm]

private theorem extend_cover (step : V → Port → V) (forest : List (Walk V Port))
    (v : V) (p q : Port) (back : step (step v p) q = v) (mem : v ∈ cover step forest) :
    ∃ enlarged, enlarged.length = forest.length ∧
      walkCost enlarged = walkCost forest + 2 ∧
      cover step enlarged = insert (step v p) (cover step forest) := by
  induction forest with
  | nil => simp [cover] at mem
  | cons walk forest ih =>
    rcases walk with ⟨root,ps⟩
    simp only [cover,Finset.mem_union] at mem
    rcases mem with first | later
    · obtain ⟨qs,len,eq⟩ := extend_trace step root ps v p q back first
      refine ⟨(root,qs) :: forest,rfl,by simp [walkCost,len]; omega,?_⟩
      rw [cover,eq,cover,Finset.insert_union]
    · obtain ⟨more,len,cost,eq⟩ := ih later
      refine ⟨(root,ps) :: more,by simp [len],by simp [walkCost,cost]; omega,?_⟩
      rw [cover,eq,cover,Finset.union_insert]

private theorem follow_cover (step : V → Port → V)
    (reversible : ∀ v p, ∃ q, step (step v p) q = v)
    (forest : List (Walk V Port)) (root : V) (ports : List Port)
    (mem : root ∈ cover step forest) :
    ∃ enlarged, enlarged.length = forest.length ∧
      walkCost enlarged + 2 * (cover step forest).card =
        walkCost forest + 2 * (cover step enlarged).card ∧
      cover step enlarged = cover step forest ∪ trace step root ports := by
  induction ports generalizing forest root with
  | nil =>
    exact ⟨forest,rfl,rfl,by simp [trace,Finset.union_singleton,Finset.insert_eq_of_mem mem]⟩
  | cons p ps ih =>
    let next := step root p
    by_cases old : next ∈ cover step forest
    · obtain ⟨more,len,cost,eq⟩ := ih forest next old
      refine ⟨more,len,cost,?_⟩
      rw [eq,trace,Finset.union_insert,Finset.insert_eq_of_mem]
      exact Finset.mem_union_left _ mem
    · obtain ⟨q,back⟩ := reversible root p
      obtain ⟨interim,ilen,icost,ieq⟩ := extend_cover step forest root p q back mem
      change cover step interim = insert next (cover step forest) at ieq
      have present : next ∈ cover step interim := by rw [ieq]; simp
      obtain ⟨more,len,cost,eq⟩ := ih interim next present
      refine ⟨more,len.trans ilen,?_,?_⟩
      · have card : (cover step interim).card = (cover step forest).card + 1 := by
          rw [ieq,Finset.card_insert_of_notMem old]
        omega
      · rw [eq,ieq,trace]
        ext y
        change y ∈ insert next (cover step forest) ∪ trace step next ps ↔
          y ∈ cover step forest ∪ insert root (trace step next ps)
        simp only [Finset.mem_union,Finset.mem_insert]
        have rootMem : y = root → y ∈ cover step forest := fun h => h ▸ mem
        have nextMem : y = next → y ∈ trace step next ps :=
          fun h => h ▸ start_mem_trace step next ps
        tauto

private theorem compress_from (step : V → Port → V)
    (reversible : ∀ v p, ∃ q, step (step v p) q = v)
    (forest walks : List (Walk V Port)) :
    ∃ compressed, compressed.length ≤ forest.length + walks.length ∧
      walkCost compressed + 2 * (cover step forest).card ≤
        walkCost forest + 2 * (cover step compressed).card ∧
      cover step compressed = cover step forest ∪ cover step walks := by
  induction walks generalizing forest with
  | nil => exact ⟨forest,by simp,le_rfl,by simp [cover]⟩
  | cons walk walks ih =>
    rcases walk with ⟨root,ports⟩
    by_cases already : root ∈ cover step forest
    · obtain ⟨more,length,weight,rep⟩ := follow_cover step reversible forest root ports already
      obtain ⟨final,flen,fw,frep⟩ := ih more
      refine ⟨final,by simp; omega,by omega,?_⟩
      rw [frep,rep,cover,Finset.union_assoc]
    · let seeded : List (Walk V Port) := (root,[]) :: forest
      have seededEq : cover step seeded = insert root (cover step forest) := by
        simp [seeded,cover,trace,Finset.singleton_union]
      have seededLen : seeded.length = forest.length+1 := rfl
      have seededCost : walkCost seeded = walkCost forest + 1 := by simp [seeded,walkCost]; omega
      have seededCard : (cover step seeded).card = (cover step forest).card + 1 := by
        rw [seededEq,Finset.card_insert_of_notMem already]
      have seededMem : root ∈ cover step seeded := by rw [seededEq]; simp
      obtain ⟨more,length,weight,rep⟩ := follow_cover step reversible seeded root ports seededMem
      obtain ⟨final,flen,fw,frep⟩ := ih more
      refine ⟨final,by simp; omega,by omega,?_⟩
      have captured : root ∈ cover step forest ∪ trace step root ports :=
        Finset.mem_union_right _ (start_mem_trace step root ports)
      rw [frep,rep,seededEq,cover,Finset.insert_union,Finset.insert_eq_of_mem captured,
        Finset.union_assoc]

/-- The union of a list of walks on reversible ports can be represented by
no more walks, with total port-code cost at most twice the size of the union. -/
theorem compress_cover (step : V → Port → V)
    (reversible : ∀ v p, ∃ q, step (step v p) q = v)
    (walks : List (Walk V Port)) :
    ∃ compressed, compressed.length ≤ walks.length ∧
      walkCost compressed ≤ 2 * (cover step walks).card ∧
      cover step compressed = cover step walks := by
  obtain ⟨compressed,length,weight,rep⟩ := compress_from step reversible [] walks
  simp only [cover,Finset.empty_union] at rep
  simp only [List.length_nil,Nat.zero_add] at length
  simp only [cover,walkCost,Finset.card_empty,Nat.mul_zero,Nat.add_zero,Nat.zero_add] at weight
  exact ⟨compressed,length,by rwa [rep] at weight,rep⟩

/-- A family of nonempty unions of at most t walks, each union having
at most ell vertices, has at most |V|^t (|Port|+2)^(2 ell) members. -/
theorem card_small_unions [Fintype V] [Fintype Port] [Nonempty V]
    (step : V → Port → V) (reversible : ∀ v p, ∃ q, step (step v p) q = v)
    (catalog : Finset (Finset V)) (t ell : ℕ)
    (witness : ∀ S ∈ catalog,
      S.Nonempty ∧ S.card ≤ ell ∧ ∃ walks : List (Walk V Port),
        walks.length ≤ t ∧ cover step walks = S) :
    catalog.card ≤ Fintype.card V ^ t * (Fintype.card Port + 2) ^ (2*ell) := by
  apply card_cover_catalog step catalog t (2*ell)
  intro S mem
  obtain ⟨filled,small,walks,count,eq⟩ := witness S mem
  obtain ⟨compressed,clen,cost,rep⟩ := compress_cover step reversible walks
  have represented := rep.trans eq
  refine ⟨compressed,?_,clen.trans count,?_,represented⟩
  · intro nil
    rw [nil,cover] at represented
    rw [← represented] at filled
    simp at filled
  · rw [eq] at cost
    omega

end WalkSchedule


namespace WalkSchedule
variable {V Port : Type} [DecidableEq V]
private theorem trace_scan (step : V → Port → V) (v : V) (ports : List Port) :
    trace step v ports = (ports.scanl step v).toFinset := by
  induction ports generalizing v with
  | nil => simp [trace]
  | cons p ps ih => simp [trace, ih]

private theorem cover_scan (step : V → Port → V) (walks : List (V × List Port)) :
    cover step walks = (walks.flatMap (fun walk => walk.2.scanl step walk.1)).toFinset := by
  induction walks with
  | nil => simp [cover]
  | cons w ws ih =>
    obtain ⟨root, ports⟩ := w
    simp [cover, trace_scan, ih, List.toFinset_append]

end WalkSchedule

open WalkSchedule in
theorem solution {V Port : Type} [DecidableEq V] [Fintype V] [Fintype Port] [Nonempty V]
    (step : V → Port → V) (reversible : ∀ v p, ∃ q, step (step v p) q = v)
    (catalog : Finset (Finset V)) (t ell : ℕ)
    (witness : ∀ S ∈ catalog, S.Nonempty ∧ S.card ≤ ell ∧
      ∃ walks : List (V × List Port), walks.length ≤ t ∧
        (walks.flatMap (fun walk => walk.2.scanl step walk.1)).toFinset = S) :
    catalog.card ≤ Fintype.card V ^ t * (Fintype.card Port + 2) ^ (2 * ell) := by
  apply card_small_unions step reversible catalog t ell
  intro S member
  obtain ⟨nonempty, small, walks, count, visits⟩ := witness S member
  exact ⟨nonempty, small, walks, count, (cover_scan step walks).trans visits⟩
