-- Prove2me | solution 1 for CombOpt.ShortestPath.theorem_2_11
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T23:51:13.494724+00:00
-- url     : https://prove2.me/submissions/2376a53f-059a-4965-92f4-765200e292ac

import Mathlib
import Definitions.hex_68.hex_e2.Def_CombOpt_ShortestPath_Digraph_IsSimpleDipath
import Definitions.hex_5f.hex_14.Def_CombOpt_ShortestPath_Digraph_HasNegativeDicircuit
import Definitions.hex_27.hex_70.Def_CombOpt_ShortestPath_Digraph_FordReachable
import Definitions.hex_b8.hex_92.Def_CombOpt_ShortestPath_Digraph_PredDefinesDipath
import Definitions.hex_c1.hex_46.Def_CombOpt_ShortestPath_Digraph_IsLeastCostDipath
import Definitions.hex_c0.hex_a3.Def_CombOpt_ShortestPath_Digraph_IsFeasiblePotential
import Definitions.hex_84.hex_41.Def_CombOpt_ShortestPath_pathCost
import Theorems.hex_3b.hex_4e.Thm_CombOpt_ShortestPath_theorem_2_12
open CombOpt.ShortestPath
private lemma ford_append {V E : Type*} {G : CombOpt.ShortestPath.Digraph V E} {r v w : V} {P Q : List E} (h : G.IsDipath r P v) (k : G.IsDipath v Q w) : G.IsDipath r (P++Q) w := by
  induction h with
  | nil => exact k
  | cons e p t _ ih => exact .cons e _ t (ih k)
private lemma ford_cost_append {E : Type*} (c : E → ℝ) (P Q : List E) : pathCost c (P++Q) = pathCost c P + pathCost c Q := by simp [pathCost]
private lemma ford_snoc {V E : Type*} {G : CombOpt.ShortestPath.Digraph V E} {r : V} {P : List E} {e : E} (h : G.IsDipath r P (G.tail e)) : G.IsDipath r (P++[e]) (G.head e) := ford_append h (.cons e [] rfl (.nil _))
private lemma ford_simple_snoc {V E : Type*} {G : CombOpt.ShortestPath.Digraph V E} {r : V} {P : List E} {e : E} (h : G.IsSimpleDipath r P (G.tail e)) (outside : G.head e ∉ r :: P.map G.head) : G.IsSimpleDipath r (P++[e]) (G.head e) := by
  refine ⟨ford_snoc h.1,?_⟩; simpa [List.map_append] using (List.nodup_append.mpr ⟨h.2,by simp,by intro a ha b hb; simp only [List.mem_singleton] at hb; subst b; exact fun eq => outside (eq ▸ ha)⟩ : ((r :: P.map G.head) ++ [G.head e]).Nodup)

private inductive FordReachBy {V E : Type*} (G : CombOpt.ShortestPath.Digraph V E) (pred : V → FordPred E) (r : V) : V → Prop where
  | root : FordReachBy G pred r r
  | step {e : E} : FordReachBy G pred r (G.tail e) → pred (G.head e) = .arc e → FordReachBy G pred r (G.head e)

private lemma ford_prefix {V E : Type*} {G : CombOpt.ShortestPath.Digraph V E} {r v : V} {P : List E} {pred : V → FordPred E} (h : G.IsSimpleDipath r P v) (k : G.PredDefinesDipath pred r v P) {q : V} (hq : q ∈ r :: P.map G.head) : ∃ Q : List E, G.IsSimpleDipath r Q q ∧ G.PredDefinesDipath pred r q Q ∧ ∀ e ∈ Q, e ∈ P := by
  induction P generalizing r with
  | nil => simp only [List.map_nil,List.mem_singleton] at hq; subst q; exact ⟨[],⟨.nil _,by simp⟩,⟨.nil _,by simp⟩,by simp⟩
  | cons e es ih =>
    rcases List.mem_cons.mp hq with eq|mem
    · subst q; exact ⟨[],⟨.nil _,by simp⟩,⟨.nil _,by simp⟩,by simp⟩
    · cases h.1 with
      | cons _ _ ht walk =>
        have nodup := List.nodup_cons.mp h.2
        obtain ⟨Q,sQ,pQ,sub⟩ := ih (r := G.head e) ⟨walk,nodup.2⟩ ⟨walk,fun f hf => k.2 f (by simp [hf])⟩ mem
        refine ⟨e::Q,⟨.cons e _ ht sQ.1,List.nodup_cons.mpr ⟨?_,sQ.2⟩⟩,⟨.cons e _ ht sQ.1,?_⟩,?_⟩
        · intro bad; apply nodup.1; rcases List.mem_cons.mp bad with hh|hh; exact List.mem_cons.mpr (.inl hh); obtain ⟨f,hf,eq⟩ := List.mem_map.mp hh; exact List.mem_cons.mpr (.inr (List.mem_map.mpr ⟨f,sub f hf,eq⟩))
        · intro f hf; rcases List.mem_cons.mp hf with rfl|hf; exact k.2 _ (by simp); exact pQ.2 f hf
        · intro f hf; rcases List.mem_cons.mp hf with rfl|hf; simp; exact List.mem_cons.mpr (.inr (sub f hf))

private lemma ford_reach_simple {V E : Type*} {G : CombOpt.ShortestPath.Digraph V E} {pred : V → FordPred E} {r v : V} (h : FordReachBy G pred r v) : ∃ P : List E, G.IsSimpleDipath r P v ∧ G.PredDefinesDipath pred r v P := by
  classical
  induction h with
  | root => exact ⟨[],⟨.nil _,by simp⟩,⟨.nil _,by simp⟩⟩
  | @step e _ he ih =>
    obtain ⟨P,hs,hp⟩ := ih
    by_cases h : G.head e ∈ r :: P.map G.head
    · obtain ⟨Q,s,p,_⟩ := ford_prefix hs hp h; exact ⟨Q,s,p⟩
    · have sn := ford_simple_snoc hs h; refine ⟨_,sn,sn.1,?_⟩; intro f hf; rcases List.mem_append.mp hf with hf|hf; exact hp.2 f hf; simpa using (List.mem_singleton.mp hf) ▸ he

private def fordKey {V E : Type*} (d : V → ℝ) (s : FordState V E) (v : V) := s.y v + ((-d v : ℝ) : WithTop ℝ)
private def exactLabel {V E : Type*} (G : CombOpt.ShortestPath.Digraph V E) (c : E → ℝ) (d : V → ℝ) (r : V) (s : FordState V E) := ∀ v, s.y v ≠ ⊤ → ∃ P, G.IsSimpleDipath r P v ∧ s.y v = ((pathCost c P : ℝ) : WithTop ℝ) ∧ ∀ t ∈ r :: P.map G.head, fordKey d s t ≤ fordKey d s v
private lemma correction_le {V E : Type*} [DecidableEq V] (G : CombOpt.ShortestPath.Digraph V E) (c : E → ℝ) (s : FordState V E) (e : E) (bad : G.IsIncorrect c s.y e) (v : V) : (G.fordCorrect c s e).y v ≤ s.y v := by
  by_cases h : v = G.head e; subst v; simpa [Digraph.fordCorrect] using bad.le; simp [Digraph.fordCorrect,h]
private lemma key_order {V E : Type*} (G : CombOpt.ShortestPath.Digraph V E) (c : E → ℝ) (d : V → ℝ) (hd : G.SatisfiesPotentialIneq c d) (s : FordState V E) (e : E) : fordKey d s (G.tail e) ≤ (s.y (G.tail e) + (c e : WithTop ℝ)) + ((-d (G.head e) : ℝ) : WithTop ℝ) := by
  unfold fordKey; rw [add_assoc,← WithTop.coe_add]; apply add_le_add_right; exact WithTop.coe_le_coe.mpr (by linarith [hd e])
private lemma ford_labels_step {V E : Type*} [DecidableEq V] (G : CombOpt.ShortestPath.Digraph V E) (c : E → ℝ) (d : V → ℝ) (hd : G.SatisfiesPotentialIneq c d) (r : V) (s : FordState V E) (old : exactLabel G c d r s) (e : E) (bad : G.IsIncorrect c s.y e) : exactLabel G c d r (G.fordCorrect c s e) := by
  let s' := G.fordCorrect c s e
  have down (v) : fordKey d s' v ≤ fordKey d s v := add_le_add_left (correction_le G c s e bad v) _
  have eq : s'.y (G.head e) = s.y (G.tail e) + (c e : WithTop ℝ) := by simp [s',Digraph.fordCorrect]
  have strict : fordKey d s' (G.head e) < fordKey d s (G.head e) := WithTop.add_lt_add_right WithTop.coe_ne_top (eq.trans_lt bad)
  have rise : fordKey d s (G.tail e) ≤ fordKey d s' (G.head e) := by simpa only [fordKey,eq] using key_order G c d hd s e
  intro v fin; change s'.y v ≠ ⊤ at fin; by_cases h : v = G.head e
  · subst v; have ft : s.y (G.tail e) ≠ ⊤ := by intro top; apply fin; simp [eq,top]
    obtain ⟨P,hp,val,keys⟩ := old _ ft
    have out : G.head e ∉ r :: P.map G.head := fun hm => strict.not_ge ((keys _ hm).trans rise)
    refine ⟨P++[e],ford_simple_snoc hp out,?_,?_⟩
    · change s'.y _ = _; rw [eq,val,ford_cost_append]; simp [pathCost]
    · intro t ht; change fordKey d s' t ≤ _; have hh : t ∈ (r :: P.map G.head) ++ [G.head e] := by simpa using ht
      rcases List.mem_append.mp hh with ht|ht
      · exact (down _).trans ((keys _ ht).trans rise)
      · rw [List.mem_singleton.mp ht]
  · have eqv : s'.y v = s.y v := by simp [s',Digraph.fordCorrect,h]
    obtain ⟨P,hp,val,keys⟩ := old v (eqv ▸ fin)
    exact ⟨P,hp,eqv.trans val,fun t ht => (down t).trans ((keys t ht).trans_eq (by change s.y v + _ = s'.y v + _; rw [eqv]))⟩

private structure fordInv {V E : Type*} (G : CombOpt.ShortestPath.Digraph V E) (c : E → ℝ) (d : V → ℝ) (r : V) (s : FordState V E) : Prop where
  labels : exactLabel G c d r s
  base : s.y r = 0
  reachable : ∀ v, s.y v ≠ ⊤ → FordReachBy G s.p r v
  finitePred : ∀ v, s.p v ≠ FordPred.undef → s.y v ≠ ⊤
  edge : ∀ e, s.p (G.head e) = FordPred.arc e → s.y (G.tail e) + (c e : WithTop ℝ) ≤ s.y (G.head e)

private lemma ford_inv_step {V E : Type*} [DecidableEq V] (G : CombOpt.ShortestPath.Digraph V E) (c : E → ℝ) (d : V → ℝ) (hd : G.SatisfiesPotentialIneq c d) (r : V) (s : FordState V E) (old : fordInv G c d r s) (e : E) (bad : G.IsIncorrect c s.y e) : fordInv G c d r (G.fordCorrect c s e) := by
  let s' := G.fordCorrect c s e
  have eq : s'.y (G.head e) = s.y (G.tail e) + (c e : WithTop ℝ) := by simp [s',Digraph.fordCorrect]
  have ft : s.y (G.tail e) ≠ ⊤ := by intro he; change s.y (G.tail e) + _ < _ at bad; simp [he] at bad
  have smaller : fordKey d s (G.tail e) < fordKey d s (G.head e) := (key_order G c d hd s e).trans_lt (WithTop.add_lt_add_right WithTop.coe_ne_top bad)
  have avoid : r ≠ G.head e := by
    obtain ⟨P,_,_,h⟩ := old.labels _ ft; intro eq; exact smaller.not_ge (eq ▸ h r (by simp))
  have order (f) (p : s.p (G.head f) = FordPred.arc f) : fordKey d s (G.tail f) ≤ fordKey d s (G.head f) := (key_order G c d hd s f).trans (add_le_add_left (old.edge f p) _)
  have keep {v} (h : FordReachBy G s.p r v) (lo : fordKey d s v < fordKey d s (G.head e)) : FordReachBy G s'.p r v := by
    induction h with
    | root => exact .root
    | @step f _ pf ih =>
      have ne : G.head f ≠ G.head e := fun t => (lt_irrefl _ (t ▸ lo)); exact .step (ih ((order f pf).trans_lt lo)) (by simpa [s',Digraph.fordCorrect,ne] using pf)
  have newhead : FordReachBy G s'.p r (G.head e) := .step (keep (old.reachable _ ft) smaller) (by simp [s',Digraph.fordCorrect])
  have transfer {v} (h : FordReachBy G s.p r v) : FordReachBy G s'.p r v := by
    induction h with
    | root => exact .root
    | @step f _ pf ih => by_cases ne : G.head f = G.head e; exact ne ▸ newhead; exact .step ih (by simpa [s',Digraph.fordCorrect,ne] using pf)
  refine ⟨ford_labels_step G c d hd r s old.labels e bad,by simpa [Digraph.fordCorrect,avoid] using old.base,?_,?_,?_⟩
  · intro v hv; by_cases ne : v = G.head e; exact ne ▸ newhead; apply transfer (old.reachable _ ?_); simpa [Digraph.fordCorrect,ne] using hv
  · intro v hp; by_cases ne : v = G.head e
    · subst v; change s'.y _ ≠ ⊤; rw [eq]; exact WithTop.add_ne_top.mpr ⟨ft,WithTop.coe_ne_top⟩
    · simpa [Digraph.fordCorrect,ne] using old.finitePred v (by simpa [Digraph.fordCorrect,ne] using hp)
  · intro f pf; by_cases ne : G.head f = G.head e
    · have fe : f = e := by simpa [Digraph.fordCorrect,ne,eq_comm] using pf
      subst f; change s'.y _ + _ ≤ s'.y _; rw [eq]; exact add_le_add_left (correction_le G c s e bad _) _
    · have oldp : s.p (G.head f) = FordPred.arc f := by simpa [Digraph.fordCorrect,ne] using pf
      exact (add_le_add_left (correction_le G c s e bad _) _).trans ((old.edge f oldp).trans_eq (by simp [Digraph.fordCorrect,ne]))

private lemma ford_initial {V E : Type*} [DecidableEq V] (G : CombOpt.ShortestPath.Digraph V E) (c : E → ℝ) (d : V → ℝ) (r : V) : fordInv G c d r (fordInit r) := by
  refine ⟨?_,by simp [fordInit],?_,?_,?_⟩
  · intro v hv; by_cases eq : v = r
    · subst v; exact ⟨[],⟨.nil _,by simp⟩,by simp [fordInit,pathCost],fun t ht => by rw [List.mem_singleton.mp ht]⟩
    · simp [fordInit,eq] at hv
  · intro v hv; by_cases eq : v = r; subst v; exact .root; simp [fordInit,eq] at hv
  · intro v hv; by_cases eq : v = r; simp [fordInit,eq]; simp [fordInit,eq] at hv
  · intro e he; by_cases eq : G.head e = r <;> simp [fordInit,eq] at he

private lemma ford_invariant {V E : Type*} [DecidableEq V] (G : CombOpt.ShortestPath.Digraph V E) (c : E → ℝ) (d : V → ℝ) (hd : G.SatisfiesPotentialIneq c d) (r : V) {s : FordState V E} (hs : G.FordReachable c r s) : fordInv G c d r s := by
  induction hs with
  | refl => exact ford_initial G c d r
  | tail _ h ih => obtain ⟨e,bad,rfl⟩ := h; exact ford_inv_step G c d hd r _ ih e bad

private lemma ford_pred_le {V E : Type*} (G : CombOpt.ShortestPath.Digraph V E) (c : E → ℝ) (s : FordState V E) (edge : ∀ e, s.p (G.head e) = .arc e → s.y (G.tail e) + (c e : WithTop ℝ) ≤ s.y (G.head e)) {u v : V} {P : List E} (walk : G.IsDipath u P v) (pred : ∀ e ∈ P, s.p (G.head e) = .arc e) : s.y u + (pathCost c P : WithTop ℝ) ≤ s.y v := by
  induction walk with
  | nil => simp [pathCost]
  | cons e P t _ ih =>
    have hh := edge e (pred e (by simp)); rw [t] at hh
    have rest := ih (fun f hf => pred f (by simp [hf]))
    simpa [pathCost,add_assoc] using (add_le_add_left hh (pathCost c P : WithTop ℝ)).trans rest

private lemma ford_terminates {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] (G : CombOpt.ShortestPath.Digraph V E) (c : E → ℝ) (d : V → ℝ) (hd : G.SatisfiesPotentialIneq c d) (r : V) : ¬ ∃ f : ℕ → FordState V E, f 0 = fordInit r ∧ ∀ n, G.FordStep c (f n) (f (n+1)) := by
  classical
  rintro ⟨f,h0,steps⟩
  have reach (n) : G.FordReachable c r (f n) := by induction n with
    | zero => rw [h0]; exact .refl
    | succ n ih => exact ih.tail (steps n)
  let vals : Set (WithTop ℝ) := insert ⊤ ((fun P => (pathCost c P : WithTop ℝ)) '' {P : List E | P.length ≤ Fintype.card V})
  have hv : vals.Finite := ((List.finite_length_le E (Fintype.card V)).image _).insert _
  letI := hv.fintype
  have mem (n v) : (f n).y v ∈ vals := by
    by_cases top : (f n).y v = ⊤; exact Set.mem_insert_iff.mpr (.inl top)
    obtain ⟨P,simple,eq,_⟩ := (ford_invariant G c d hd r (reach n)).labels v top
    exact Set.mem_insert_iff.mpr (.inr ⟨P,by simpa using (List.nodup_cons.mp simple.2).2.length_le_card,eq.symm⟩)
  let g (n : ℕ) (v : V) : vals := ⟨(f n).y v,mem n v⟩
  have dec : StrictAnti g := by
    apply strictAnti_nat_of_succ_lt; intro n; obtain ⟨e,bad,eq⟩ := steps n
    apply lt_of_le_of_ne
    · intro v; change (f (n+1)).y v ≤ (f n).y v; rw [eq]; exact correction_le G c _ e bad v
    · intro same; have h := congrArg Subtype.val (congrFun same (G.head e)); change (f (n+1)).y (G.head e) = (f n).y (G.head e) at h; rw [eq] at h; simp only [Digraph.fordCorrect,Function.update_self] at h; exact bad.ne h
  exact Set.infinite_range_of_injective dec.injective (Set.toFinite _)

private lemma ford_walk_lower {V E : Type*} (G : CombOpt.ShortestPath.Digraph V E) (c : E → ℝ) (s : FordState V E) (clean : ∀ e, ¬ G.IsIncorrect c s.y e) {u v : V} {P : List E} (walk : G.IsDipath u P v) : s.y v ≤ s.y u + (pathCost c P : WithTop ℝ) := by
  induction walk with
  | nil => simp [pathCost]
  | cons e P t _ ih =>
    have edge := le_of_not_gt (clean e); change s.y (G.head e) ≤ s.y (G.tail e) + (c e : WithTop ℝ) at edge; rw [t] at edge
    simpa [pathCost,add_assoc] using ih.trans (add_le_add_left edge (pathCost c P : WithTop ℝ))
private lemma ford_finish {V E : Type*} [DecidableEq V] (G : CombOpt.ShortestPath.Digraph V E) (c : E → ℝ) (d : V → ℝ) (hd : G.SatisfiesPotentialIneq c d) (r : V) (allpaths : ∀ v, ∃ P, G.IsDipath r P v) (s : FordState V E) (hs : G.FordReachable c r s) (clean : ∀ e, ¬ G.IsIncorrect c s.y e) : ∃ y : V → ℝ, G.IsFeasiblePotential c r y ∧ (∀ v, s.y v = ((y v : ℝ) : WithTop ℝ)) ∧ ∀ v, ∃ P, G.PredDefinesDipath s.p r v P ∧ G.IsLeastCostDipath c r v P ∧ pathCost c P = y v := by
  classical
  have inv := ford_invariant G c d hd r hs
  have bound {v P} (w : G.IsDipath r P v) : s.y v ≤ (pathCost c P : WithTop ℝ) := by simpa only [inv.base,zero_add] using ford_walk_lower G c s clean w
  have finite (v) : s.y v ≠ ⊤ := by obtain ⟨P,w⟩ := allpaths v; exact ((bound w).trans_lt (WithTop.coe_lt_top _)).ne
  let y v := (s.y v).untop (finite v)
  have eq (v) : s.y v = (y v : WithTop ℝ) := (WithTop.coe_untop _ _).symm
  refine ⟨y,⟨?_,?_⟩,eq,?_⟩
  · intro e; have h := le_of_not_gt (clean e); change s.y (G.head e) ≤ s.y (G.tail e) + (c e : WithTop ℝ) at h; rw [eq,eq (G.tail e),← WithTop.coe_add] at h; exact WithTop.coe_le_coe.mp h
  · apply WithTop.coe_injective; rw [← eq,inv.base]; rfl
  · intro v; obtain ⟨P,hs,p⟩ := ford_reach_simple (inv.reachable v (finite v))
    have hu := ford_pred_le G c s inv.edge hs.1 p.2; rw [inv.base,zero_add,eq v] at hu
    have hl := bound hs.1; rw [eq v] at hl
    have val := WithTop.coe_injective (le_antisymm hu hl)
    refine ⟨P,p,⟨hs.1,?_⟩,val⟩
    intro Q w; have q := bound w; rw [eq v] at q; exact val.trans_le (WithTop.coe_le_coe.mp q)

theorem solution {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] (G : CombOpt.ShortestPath.Digraph V E)
    (c : E → ℝ) (r : V) (hc : ¬ G.HasNegativeDicircuit c) :
    (¬ ∃ f : ℕ → FordState V E, f 0 = fordInit r ∧ ∀ n : ℕ, G.FordStep c (f n) (f (n + 1))) ∧
    ((∀ v : V, ∃ P : List E, G.IsDipath r P v) →
      ∀ s : FordState V E, G.FordReachable c r s → (∀ e : E, ¬ G.IsIncorrect c s.y e) →
        ∃ y : V → ℝ, G.IsFeasiblePotential c r y ∧ (∀ v : V, s.y v = ((y v : ℝ) : WithTop ℝ)) ∧
          ∀ v : V, ∃ P : List E, G.PredDefinesDipath s.p r v P ∧
            G.IsLeastCostDipath c r v P ∧ pathCost c P = y v) := by
  classical
  obtain ⟨d,hd⟩ := (CombOpt.ShortestPath.theorem_2_12 G c).mpr hc
  exact ⟨ford_terminates G c d hd r,ford_finish G c d hd r⟩
