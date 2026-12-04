-- Prove2me | solution 1 for MinDegST.Chains.half_flow_augmenting_chains
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-04T00:07:30.47859+00:00
-- url     : https://prove2.me/submissions/1ce53310-4f9c-477e-95cd-e20bde318661

import Mathlib
import Definitions.hex_0f.hex_30.Def_MinDegST_AddOne_Graph
import Definitions.hex_14.hex_aa.Def_MinDegST_AddOne_Molecules
import Definitions.hex_e6.hex_ab.Def_MinDegST_AddOne_PathEncoding
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Set
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.ByContra
import Mathlib.Data.List.Nodup
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Nat.Cast.Basic
import Mathlib.Algebra.Group.Action.Defs
import Definitions.hex_57.hex_1c.Def_MinDegST_RAMStmt
import Definitions.hex_fe.hex_ac.Def_MinDegST_ChainProgram
import Theorems.hex_2d.hex_f9.Thm_MinDegST_AddOne_lemma_16_5

set_option maxHeartbeats 2000000

section
set_option autoImplicit false

open Classical

namespace MinDegST.AddOne.Dev.L169

variable {n : ℕ}

def Conn (F : SimpleGraph (Fin n)) (S : Finset (Fin n)) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, ∃ p : F.Walk u v, ∀ a ∈ p.support, a ∈ S

lemma mem_pathVerts {F : SimpleGraph (Fin n)} {x y v : Fin n} :
    v ∈ pathVerts F x y ↔ ∃ p : F.Walk x y, p.IsPath ∧ v ∈ p.support := by
  simp [pathVerts]

lemma path_sub_walk {F : SimpleGraph (Fin n)} (hF : F.IsAcyclic) {u v : Fin n}
    {p q : F.Walk u v} (hp : p.IsPath) : ∀ a ∈ p.support, a ∈ q.support := by
  classical
  intro a ha
  have h : (⟨p, hp⟩ : F.Path u v) = q.toPath := hF.path_unique _ _
  have h' : p = (q.toPath : F.Walk u v) := congrArg Subtype.val h
  rw [h'] at ha
  exact SimpleGraph.Walk.support_toPath_subset q ha

lemma pathVerts_sub_conn {F : SimpleGraph (Fin n)} (hF : F.IsAcyclic) {S : Finset (Fin n)}
    (hS : Conn F S) {u v : Fin n} (hu : u ∈ S) (hv : v ∈ S) : pathVerts F u v ⊆ S := by
  intro a ha
  obtain ⟨p, hp, hap⟩ := mem_pathVerts.1 ha
  obtain ⟨q, hq⟩ := hS u hu v hv
  exact hq a (path_sub_walk hF hp a hap)

lemma conn_of_center {F : SimpleGraph (Fin n)} {S : Finset (Fin n)} (c : Fin n)
    (h : ∀ u ∈ S, ∃ p : F.Walk u c, ∀ a ∈ p.support, a ∈ S) : Conn F S := by
  intro u hu v hv
  obtain ⟨p, hp⟩ := h u hu
  obtain ⟨q, hq⟩ := h v hv
  refine ⟨p.append q.reverse, fun a ha => ?_⟩
  rw [SimpleGraph.Walk.mem_support_append_iff, SimpleGraph.Walk.support_reverse,
    List.mem_reverse] at ha
  exact ha.elim (hp a) (hq a)

lemma conn_reach (F H : SimpleGraph (Fin n)) (hHF : H ≤ F) (x : Fin n) (S : Finset (Fin n))
    (hS : ∀ v, v ∈ S ↔ H.Reachable x v) : Conn F S := by
  classical
  refine conn_of_center x (fun u hu => ?_)
  obtain ⟨p⟩ := ((hS u).1 hu).symm
  refine ⟨p.mapLe hHF, fun a ha => ?_⟩
  rw [SimpleGraph.Walk.support_mapLe_eq_support] at ha
  exact (hS a).2 (((hS u).1 hu).trans ⟨p.takeUntil a ha⟩)

lemma conn_verts (F : SimpleGraph (Fin n)) (μ : Molecule n) : Conn F (μ.verts F) := by
  cases μ with
  | normal x y =>
    exact conn_reach F (F.deleteEdges {s(x, y)}) (SimpleGraph.deleteEdges_le _) x _ (fun v => by simp [Molecule.verts])
  | special r =>
    exact conn_reach F F le_rfl r _ (fun v => by simp [Molecule.verts])

lemma conn_pathVerts {F : SimpleGraph (Fin n)} (x y : Fin n) : F.IsAcyclic → Conn F (pathVerts F x y) := by
  classical
  intro hF u hu v hv
  obtain ⟨p, hp, hup⟩ := mem_pathVerts.1 hu
  have hvp : v ∈ p.support := by
    obtain ⟨p', hp', hvp'⟩ := mem_pathVerts.1 hv
    exact path_sub_walk hF hp' v hvp'
  refine ⟨(p.takeUntil u hup).reverse.append (p.takeUntil v hvp), fun a ha => ?_⟩
  refine mem_pathVerts.2 ⟨p, hp, ?_⟩
  rw [SimpleGraph.Walk.mem_support_append_iff, SimpleGraph.Walk.support_reverse,
    List.mem_reverse] at ha
  rcases ha with ha | ha
  · exact p.support_takeUntil_subset hup ha
  · exact p.support_takeUntil_subset hvp ha

def Inv (F : SimpleGraph (Fin n)) (k : ℕ) (T : Finset (Fin n)) (Q : Finset (Finset (Fin n))) : Prop :=
  (∀ R ∈ Q, R ⊆ T ∧ Conn F R ∧ R.Nonempty) ∧
  (∀ R ∈ Q, ∀ R' ∈ Q, ∀ a ∈ R, a ∈ R' → R = R') ∧
  (∀ u ∈ T, Slack k F u → ∃ R ∈ Q, u ∈ R)

lemma inv_init (F : SimpleGraph (Fin n)) (k : ℕ) (T : Finset (Fin n)) :
    Inv F k T (regionInit k F T) := by
  classical
  have hm : ∀ R, R ∈ regionInit k F T ↔ ∃ u, (u ∈ T ∧ Slack k F u) ∧ {u} = R := by
    intro R; simp [regionInit]
  refine ⟨?_, ?_, ?_⟩
  · intro R hR
    obtain ⟨u, ⟨hu, _⟩, rfl⟩ := (hm R).1 hR
    refine ⟨by simpa using hu, ?_, Finset.singleton_nonempty u⟩
    intro a ha b hb
    rw [Finset.mem_singleton] at ha hb
    subst a; subst b
    exact ⟨SimpleGraph.Walk.nil, by simp⟩
  · intro R hR R' hR' a ha ha'
    obtain ⟨u, _, rfl⟩ := (hm R).1 hR
    obtain ⟨u', _, rfl⟩ := (hm R').1 hR'
    rw [Finset.mem_singleton] at ha ha'
    rw [← ha, ← ha']
  · intro u hu hs
    exact ⟨{u}, (hm _).2 ⟨u, ⟨hu, hs⟩, rfl⟩, by simp⟩

lemma inv_step {G F : SimpleGraph (Fin n)} (hF : F.IsAcyclic) {k : ℕ} {T : Finset (Fin n)}
    (hT : Conn F T) {Q Q' : Finset (Finset (Fin n))} (h : Inv F k T Q) (hs : RegionStep G F Q Q') :
    Inv F k T Q' := by
  classical
  obtain ⟨x, y, R1, R2, h1, h2, _, hx, hy, _, rfl⟩ := hs
  obtain ⟨hA, hB, hC⟩ := h
  have hxT : x ∈ T := (hA R1 h1).1 hx
  have hyT : y ∈ T := (hA R2 h2).1 hy
  set P := pathVerts F x y with hP
  set U := (Q.filter fun R => (R ∩ P).Nonempty).biUnion id ∪ P with hU
  have hPT : P ⊆ T := pathVerts_sub_conn hF hT hxT hyT
  have hPc : Conn F P := conn_pathVerts x y hF
  have hxP : x ∈ P := by
    obtain ⟨q, _⟩ := hT x hxT y hyT
    exact mem_pathVerts.2 ⟨(q.toPath : F.Walk x y), q.toPath.2, SimpleGraph.Walk.start_mem_support _⟩
  have hmemU : ∀ a, a ∈ U ↔ (∃ R ∈ Q, (R ∩ P).Nonempty ∧ a ∈ R) ∨ a ∈ P := by
    intro a
    simp only [hU, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter, id]
    constructor
    · rintro (⟨R, ⟨h1, h2⟩, h3⟩ | h)
      exacts [Or.inl ⟨R, h1, h2, h3⟩, Or.inr h]
    · rintro (⟨R, h1, h2, h3⟩ | h)
      exacts [Or.inl ⟨R, ⟨h1, h2⟩, h3⟩, Or.inr h]
  have hUc : Conn F U := by
    refine conn_of_center x (fun u hu => ?_)
    have fromP : ∀ b ∈ P, ∃ p : F.Walk b x, ∀ a ∈ p.support, a ∈ U := by
      intro b hb
      obtain ⟨p, hp⟩ := hPc b hb x hxP
      exact ⟨p, fun a ha => (hmemU a).2 (Or.inr (hp a ha))⟩
    rcases (hmemU u).1 hu with ⟨R, hR, hne, huR⟩ | huP
    · obtain ⟨b, hb⟩ := hne
      rw [Finset.mem_inter] at hb
      obtain ⟨p, hp⟩ := (hA R hR).2.1 u huR b hb.1
      obtain ⟨q, hq⟩ := fromP b hb.2
      refine ⟨p.append q, fun a ha => ?_⟩
      rcases (SimpleGraph.Walk.mem_support_append_iff _ _).1 ha with ha | ha
      · exact (hmemU a).2 (Or.inl ⟨R, hR, ⟨b, Finset.mem_inter.2 hb⟩, hp a ha⟩)
      · exact hq a ha
    · exact fromP u huP
  have hUT : U ⊆ T := by
    intro a ha
    rcases (hmemU a).1 ha with ⟨R, hR, _, haR⟩ | haP
    exacts [(hA R hR).1 haR, hPT haP]
  have hdis : ∀ R ∈ Q, ¬ (R ∩ P).Nonempty → ∀ a ∈ U, a ∈ R → False := by
    intro R hR hne a haU haR
    rcases (hmemU a).1 haU with ⟨R', hR', hne', haR'⟩ | haP
    · have := hB R' hR' R hR a haR' haR
      exact hne (this ▸ hne')
    · exact hne ⟨a, Finset.mem_inter.2 ⟨haR, haP⟩⟩
  refine ⟨?_, ?_, ?_⟩
  · intro R hR
    rcases Finset.mem_insert.1 hR with rfl | hR
    · exact ⟨hUT, hUc, ⟨x, (hmemU x).2 (Or.inr hxP)⟩⟩
    · exact hA R (Finset.mem_filter.1 hR).1
  · intro R hR R' hR' a ha ha'
    rcases Finset.mem_insert.1 hR with h | h <;> rcases Finset.mem_insert.1 hR' with h' | h'
    · rw [h, h']
    · rw [h] at ha
      exact (hdis R' (Finset.mem_filter.1 h').1 (Finset.mem_filter.1 h').2 a ha ha').elim
    · rw [h'] at ha'
      exact (hdis R (Finset.mem_filter.1 h).1 (Finset.mem_filter.1 h).2 a ha' ha).elim
    · exact hB R (Finset.mem_filter.1 h).1 R' (Finset.mem_filter.1 h').1 a ha ha'
  · intro u hu hs
    obtain ⟨R, hR, huR⟩ := hC u hu hs
    by_cases hne : (R ∩ P).Nonempty
    · exact ⟨U, Finset.mem_insert_self _ _, (hmemU u).2 (Or.inl ⟨R, hR, hne, huR⟩)⟩
    · exact ⟨R, Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨hR, hne⟩), huR⟩

structure RegFacts (F : SimpleGraph (Fin n)) (k : ℕ) (M : Finset (Molecule n))
    (Q : Finset (Finset (Fin n))) : Prop where
  mol : ∀ R ∈ Q, ∃ μ ∈ M, R ⊆ μ.verts F
  conn : ∀ R ∈ Q, Conn F R
  nonempty : ∀ R ∈ Q, R.Nonempty
  disj : ∀ R ∈ Q, ∀ R' ∈ Q, ∀ a ∈ R, a ∈ R' → R = R'
  slack : ∀ μ ∈ M, ∀ u ∈ μ.verts F, Slack k F u → ∃ R ∈ Q, u ∈ R

lemma regFacts {G F : SimpleGraph (Fin n)} (hF : F.IsAcyclic) {k : ℕ} {M : Finset (Molecule n)}
    {Q : Finset (Finset (Fin n))} (hM : IsMolDecomp F M) (h : IsRegionsOf G F k M Q) :
    RegFacts F k M Q := by
  classical
  obtain ⟨Qm, hQm, rfl⟩ := h
  have hinv : ∀ μ ∈ M, Inv F k (μ.verts F) (Qm μ) := by
    intro μ hμ
    have h := (hQm μ hμ).1
    generalize Qm μ = Z at h ⊢
    induction h with
    | refl => exact inv_init _ _ _
    | tail _ hs ih => exact inv_step hF (conn_verts F μ) ih hs
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro R hR
    obtain ⟨μ, hμ, h⟩ := Finset.mem_biUnion.1 hR
    exact ⟨μ, hμ, ((hinv μ hμ).1 R h).1⟩
  · intro R hR
    obtain ⟨μ, hμ, h⟩ := Finset.mem_biUnion.1 hR
    exact ((hinv μ hμ).1 R h).2.1
  · intro R hR
    obtain ⟨μ, hμ, h⟩ := Finset.mem_biUnion.1 hR
    exact ((hinv μ hμ).1 R h).2.2
  · intro R hR R' hR' a ha ha'
    obtain ⟨μ, hμ, h⟩ := Finset.mem_biUnion.1 hR
    obtain ⟨ν, hν, h'⟩ := Finset.mem_biUnion.1 hR'
    have hμν : μ = ν := by
      by_contra hne
      exact Finset.disjoint_left.1 (hM.2.1 μ hμ ν hν hne)
        (((hinv μ hμ).1 R h).1 ha) (((hinv ν hν).1 R' h').1 ha')
    subst hμν
    exact (hinv μ hμ).2.1 R h R' h' a ha ha'
  · intro μ hμ u hu hs
    obtain ⟨R, hR, huR⟩ := (hinv μ hμ).2.2 u hu hs
    exact ⟨R, Finset.mem_biUnion.2 ⟨μ, hμ, hR⟩, huR⟩

/-! ### Flows from a family of `s`–`t` walks -/

section
variable {α : Type} [DecidableEq α]

end

/-! ### Rooted forests -/

lemma path_len {F : SimpleGraph (Fin n)} (hF : F.IsAcyclic) {u v : Fin n} {p : F.Walk u v}
    (hp : p.IsPath) : p.length = F.dist u v := by
  obtain ⟨q, hq, hql⟩ := SimpleGraph.Reachable.exists_path_of_dist ⟨p⟩
  have h : (⟨p, hp⟩ : F.Path u v) = ⟨q, hq⟩ := hF.path_unique _ _
  have h' : p = q := congrArg Subtype.val h
  rw [h', hql]

lemma adj_dist {F : SimpleGraph (Fin n)} (hF : F.IsAcyclic) {v d r : Fin n} (h : F.Adj v d)
    (hr : F.Reachable v r) : F.dist d r + 1 = F.dist v r ∨ F.dist v r + 1 = F.dist d r := by
  classical
  obtain ⟨q, hq, hql⟩ := hr.exists_path_of_dist
  by_cases hd : d ∈ q.support
  · left
    have h1 := path_len hF (hq.dropUntil hd)
    have h2 := congrArg SimpleGraph.Walk.length (q.take_spec hd)
    rw [SimpleGraph.Walk.length_append] at h2
    have h3 := path_len hF (hq.takeUntil hd)
    rw [SimpleGraph.dist_eq_one_iff_adj.2 h] at h3
    omega
  · right
    have : (SimpleGraph.Walk.cons h.symm q).IsPath := hq.cons hd
    have := path_len hF this
    rw [SimpleGraph.Walk.length_cons] at this
    omega

lemma par_unique {F : SimpleGraph (Fin n)} (hF : F.IsAcyclic) {v p p' r : Fin n} (h : F.Adj p v)
    (h' : F.Adj p' v) (hr : F.Reachable v r) (e : F.dist v r = F.dist p r + 1)
    (e' : F.dist v r = F.dist p' r + 1) : p = p' := by
  classical
  have key : ∀ p : Fin n, F.Adj p v → F.dist v r = F.dist p r + 1 →
      ∃ q : F.Walk p r, (SimpleGraph.Walk.cons h.symm (SimpleGraph.Walk.nil) : F.Walk v _).length = 1 ∧
        q.IsPath ∧ v ∉ q.support := by
    intro p hp e
    obtain ⟨q, hq, hql⟩ := (hp.reachable.trans hr).exists_path_of_dist
    refine ⟨q, rfl, hq, fun hv => ?_⟩
    have h1 := path_len hF (hq.dropUntil hv)
    have h2 := q.length_dropUntil_le_length hv
    omega
  obtain ⟨q, _, hq, hvq⟩ := key p h e
  obtain ⟨q', _, hq', hvq'⟩ := key p' h' e'
  have a : (SimpleGraph.Walk.cons h.symm q).IsPath := hq.cons hvq
  have b : (SimpleGraph.Walk.cons h'.symm q').IsPath := hq'.cons hvq'
  have hab : (⟨_, a⟩ : F.Path v r) = ⟨_, b⟩ := hF.path_unique _ _
  have := congrArg (fun x : F.Path v r => (x : F.Walk v r).snd) hab
  simpa using this

lemma exists_par_path {F : SimpleGraph (Fin n)} {c p r : Fin n} (h : F.Adj p c)
    (hr : F.Reachable p r) (e : F.dist c r = F.dist p r + 1) :
    ∃ q : F.Walk p r, q.IsPath ∧ c ∉ q.support ∧ (SimpleGraph.Walk.cons h.symm q).IsPath := by
  classical
  obtain ⟨q, hq, hql⟩ := hr.exists_path_of_dist
  have hc : c ∉ q.support := by
    intro hc
    have h1 : F.dist c r ≤ (q.dropUntil c hc).length := SimpleGraph.dist_le _
    have h2 := q.length_dropUntil_le_length hc
    omega
  exact ⟨q, hq, hc, hq.cons hc⟩

noncomputable def rho (F : SimpleGraph (Fin n)) (M : Finset (Molecule n)) (v : Fin n) : Fin n :=
  if h : Covered F M v then (Classical.choose h).root else v

/-- `p` is the parent of the covered node `d`. -/
def Par (F : SimpleGraph (Fin n)) (M : Finset (Molecule n)) (p d : Fin n) : Prop :=
  F.Adj p d ∧ Covered F M d ∧ F.dist d (rho F M d) = F.dist p (rho F M d) + 1

lemma reach_root {F : SimpleGraph (Fin n)} {μ : Molecule n} (hμ : μ.IsOf F) {v : Fin n}
    (hv : v ∈ μ.verts F) : F.Reachable v μ.root := by
  cases μ with
  | normal x y =>
    simp [Molecule.verts] at hv
    exact (hv.mono (SimpleGraph.deleteEdges_le _)).symm.trans (SimpleGraph.Adj.reachable hμ)
  | special r =>
    simp [Molecule.verts] at hv
    exact hv.symm

lemma mol_unique {F : SimpleGraph (Fin n)} {M : Finset (Molecule n)} (hM : IsMolDecomp F M)
    {μ ν : Molecule n} (hμ : μ ∈ M) (hν : ν ∈ M) {v : Fin n} (h : v ∈ μ.verts F)
    (h' : v ∈ ν.verts F) : μ = ν := by
  by_contra hne
  exact Finset.disjoint_left.1 (hM.2.1 μ hμ ν hν hne) h h'

lemma rho_eq {F : SimpleGraph (Fin n)} {M : Finset (Molecule n)} (hM : IsMolDecomp F M)
    {μ : Molecule n} (hμ : μ ∈ M) {v : Fin n} (hv : v ∈ μ.verts F) : rho F M v = μ.root := by
  have h : Covered F M v := ⟨μ, hμ, hv⟩
  unfold rho
  rw [dif_pos h]
  have := Classical.choose_spec h
  rw [mol_unique hM this.1 hμ this.2 hv]

lemma reach_rho {F : SimpleGraph (Fin n)} {M : Finset (Molecule n)} (hM : IsMolDecomp F M)
    {v : Fin n} (h : Covered F M v) : F.Reachable v (rho F M v) := by
  obtain ⟨μ, hμ, hv⟩ := h
  rw [rho_eq hM hμ hv]
  exact reach_root (hM.1 μ hμ) hv

lemma normal_closed {F : SimpleGraph (Fin n)} (hF : F.IsAcyclic) {M : Finset (Molecule n)}
    (hM : IsMolDecomp F M) {x y a b : Fin n} (hμ : Molecule.normal x y ∈ M)
    (ha : a ∈ (Molecule.normal x y).verts F) (h : F.Adj a b)
    (hb : b ∉ (Molecule.normal x y).verts F) : a = x ∧ b = y := by
  have ha' : (F.deleteEdges {s(x, y)}).Reachable x a := by simpa [Molecule.verts] using ha
  by_cases he : s(a, b) = s(x, y)
  · rcases Sym2.eq_iff.1 he with h1 | ⟨h1, h2⟩
    · exact h1
    · rw [h1] at ha
      exact (hM.2.2 x y hμ _ hμ ha).elim
  · refine (hb ?_).elim
    have : (F.deleteEdges {s(x, y)}).Adj a b := by
      rw [SimpleGraph.deleteEdges_adj]
      exact ⟨h, by simpa using he⟩
    simpa [Molecule.verts] using ha'.trans this.reachable

/-- A neighbour farther from the root stays in the molecule. -/
lemma child_mem {F : SimpleGraph (Fin n)} (hF : F.IsAcyclic) {M : Finset (Molecule n)}
    (hM : IsMolDecomp F M) {μ : Molecule n} (hμ : μ ∈ M) {c d : Fin n} (hc : c ∈ μ.verts F)
    (h : F.Adj c d) (e : F.dist d μ.root = F.dist c μ.root + 1) : d ∈ μ.verts F := by
  by_contra hd
  cases μ with
  | normal x y =>
    have := (normal_closed hF hM hμ hc h hd).2
    rw [this] at e
    simp [Molecule.root] at e
  | special r =>
    apply hd
    simp [Molecule.verts] at hc ⊢
    exact hc.trans h.reachable

lemma par_below {F : SimpleGraph (Fin n)} {M : Finset (Molecule n)} (hM : IsMolDecomp F M)
    {p c : Fin n} (h : Par F M p c) : Below F M c p := by
  obtain ⟨hadj, hcov, e⟩ := h
  obtain ⟨μ, hμ, hc⟩ := hcov
  rw [rho_eq hM hμ hc] at e
  have hr : F.Reachable p μ.root := hadj.reachable.trans (reach_root (hM.1 μ hμ) hc)
  obtain ⟨q, _, _, hq⟩ := exists_par_path hadj hr e
  refine ⟨μ, hμ, hc, hadj.ne.symm, mem_pathVerts.2 ⟨_, hq, ?_⟩⟩
  rw [SimpleGraph.Walk.support_cons]
  exact List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support _)

lemma par_uniq {F : SimpleGraph (Fin n)} (hF : F.IsAcyclic) {M : Finset (Molecule n)}
    (hM : IsMolDecomp F M) {p p' d : Fin n} (h : Par F M p d) (h' : Par F M p' d) : p = p' :=
  par_unique hF h.1 h'.1 (reach_rho hM h.2.1) h.2.2 h'.2.2

/-- The node of a region whose parent is outside the region is the closest one to the root. -/
lemma top_le {F : SimpleGraph (Fin n)} (hF : F.IsAcyclic) {k : ℕ} {M : Finset (Molecule n)}
    (hM : IsMolDecomp F M) {Q : Finset (Finset (Fin n))} (hQ : RegFacts F k M Q)
    {R : Finset (Fin n)} (hR : R ∈ Q) {e p w : Fin n} (he : e ∈ R) (hw : w ∈ R) (hp : p ∉ R)
    (h : Par F M p e) : F.dist e (rho F M w) = F.dist w (rho F M w) → e = w := by
  classical
  intro heq
  obtain ⟨μ, hμ, hRμ⟩ := hQ.mol R hR
  have ew := rho_eq hM hμ (hRμ hw)
  obtain ⟨hadj, _, ed⟩ := h
  rw [rho_eq hM hμ (hRμ he)] at ed
  rw [ew] at heq
  have hr : F.Reachable p μ.root := hadj.reachable.trans (reach_root (hM.1 μ hμ) (hRμ he))
  obtain ⟨q, _, _, hq⟩ := exists_par_path hadj hr ed
  have hdis : ∀ a ∈ q.support, a ∉ R := by
    intro a ha haR
    have ha' : a ∈ (SimpleGraph.Walk.cons hadj.symm q).support := by
      rw [SimpleGraph.Walk.support_cons]; exact List.mem_cons_of_mem _ ha
    obtain ⟨w', hw'⟩ := hQ.conn R hR e he a haR
    have h1 := hq.takeUntil ha'
    have h2 : p ∈ ((SimpleGraph.Walk.cons hadj.symm q).takeUntil a ha').support := by
      have hae : e ≠ a := by
        rintro rfl
        rw [SimpleGraph.Walk.cons_isPath_iff] at hq
        exact hq.2 ha
      rw [SimpleGraph.Walk.takeUntil_cons ha hae, SimpleGraph.Walk.support_cons]
      exact List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support _)
    exact hp (hw' p (path_sub_walk hF h1 p h2))
  obtain ⟨w0, hw0⟩ := hQ.conn R hR w hw e he
  set w1 : F.Walk w e := (w0.toPath : F.Walk w e) with hw1
  have hw1p : w1.IsPath := w0.toPath.2
  have hw1s : ∀ a ∈ w1.support, a ∈ R := fun a ha =>
    hw0 a (path_sub_walk hF (q := w0) hw1p a ha)
  have happ : (w1.append (SimpleGraph.Walk.cons hadj.symm q)).IsPath := by
    rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_append,
      SimpleGraph.Walk.support_cons, List.tail_cons, List.nodup_append]
    rw [SimpleGraph.Walk.cons_isPath_iff] at hq
    refine ⟨hw1p.support_nodup, hq.1.support_nodup, fun a ha b hb hab => ?_⟩
    subst hab
    exact hdis a hb (hw1s a ha)
  have l1 := path_len hF happ
  have l2 := path_len hF hq
  rw [SimpleGraph.Walk.length_append] at l1
  have : w1.length = 0 := by omega
  exact (SimpleGraph.Walk.eq_of_length_eq_zero this).symm

/-! ### Counting in forests -/

/-! ### The explicit flow -/

end MinDegST.AddOne.Dev.L169

namespace MinDegST.AddOne

end MinDegST.AddOne

end

section
set_option autoImplicit false

namespace MinDegST.RAM

open Function

section rules
variable {V : ℕ} {σ : Regs} {Q : ℕ → Regs → Prop}

end rules

/-! ### Rules for natural-number values -/

section natRules
variable {V : ℕ} {σ : Regs} {Q : ℕ → Regs → Prop}

end natRules

end MinDegST.RAM
end

section
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace MinDegST.Enc

open MinDegST.RAM Function

theorem mem_addEdge (g : ℕ → List ℕ) (a b v w : ℕ) :
    w ∈ addEdge g a b v ↔ w ∈ g v ∨ (v = a ∧ w = b) ∨ (v = b ∧ w = a) := by
  unfold addEdge
  by_cases hb : v = b
  · subst hb
    by_cases ha : v = a
    · subst ha; simp [or_comm]
    · simp [ha, or_comm]
  · by_cases ha : v = a
    · subst ha; simp [hb, or_comm]
    · simp [ha, hb]

theorem nbrFrom_snoc (g : ℕ → List ℕ) (e : ℕ × ℕ) (es) :
    nbrFrom g (es ++ [e]) = addEdge (nbrFrom g es) e.1 e.2 := by
  simp [nbrFrom]

theorem mem_nbr (es : List (ℕ × ℕ)) (v w : ℕ) : w ∈ nbr es v ↔ (v, w) ∈ es ∨ (w, v) ∈ es := by
  unfold nbr
  induction es using List.reverseRecOn with
  | nil => simp [nbrFrom]
  | append_singleton es e ih =>
    obtain ⟨a, b⟩ := e
    rw [nbrFrom_snoc, mem_addEdge, ih]
    simp only [List.mem_append, List.mem_singleton, Prod.mk.injEq]
    tauto

theorem nbr_symm (es : List (ℕ × ℕ)) (v w : ℕ) : w ∈ nbr es v ↔ v ∈ nbr es w := by
  rw [mem_nbr, mem_nbr, or_comm]

end MinDegST.Enc
end

section
set_option autoImplicit false

open Classical

namespace MinDegST.AddOne.L161

open MinDegST.Enc MinDegST.AddOne.Dev.L169

variable {n : ℕ}

/-! ## Values of the instance -/

def val2 (e : Fin n × Fin n) : ℕ × ℕ := (e.1.val, e.2.val)

def molT : Molecule n → ℕ × ℕ × ℕ
  | .normal x y => (0, x.val, y.val)
  | .special r => (1, r.val, r.val)

def dataOf (k : ℕ) (es fs : List (Fin n × Fin n)) (lM : List (Molecule n))
    (l𝓡 : List (List (Fin n))) : Data :=
  ⟨n, k, es.map val2, fs.map val2, lM.map molT, l𝓡.map (fun S => S.map Fin.val)⟩

def src : Molecule n → Fin n
  | .normal x _ => x
  | .special r => r

lemma molT_src (μ : Molecule n) : (molT μ).2.1 = (src μ).val := by cases μ <;> rfl

/-! ## Adjacency lists -/

lemma mem_vals {H : SimpleGraph (Fin n)} {l : List (Fin n × Fin n)} (h : IsEdgeListOf H l)
    (a b : ℕ) : (a, b) ∈ l.map val2 → ∃ u v : Fin n, u.val = a ∧ v.val = b ∧ H.Adj u v := by
  intro hm
  obtain ⟨e, he, ee⟩ := List.mem_map.1 hm
  simp only [val2, Prod.mk.injEq] at ee
  exact ⟨e.1, e.2, ee.1, ee.2, h.1 e he⟩

lemma adj_mem {H : SimpleGraph (Fin n)} {l : List (Fin n × Fin n)} (h : IsEdgeListOf H l)
    {u v : Fin n} (a : H.Adj u v) : (u.val, v.val) ∈ l.map val2 ∨ (v.val, u.val) ∈ l.map val2 := by
  have := h.2.2 s(u, v) a
  obtain ⟨e, he, ee⟩ := List.mem_map.1 this
  rcases Sym2.eq_iff.1 ee with ⟨a1, a2⟩ | ⟨a1, a2⟩
  · exact Or.inl (List.mem_map.2 ⟨e, he, by simp [val2, a1, a2]⟩)
  · exact Or.inr (List.mem_map.2 ⟨e, he, by simp [val2, a1, a2]⟩)

lemma nbr_adj {H : SimpleGraph (Fin n)} {l : List (Fin n × Fin n)} (h : IsEdgeListOf H l)
    (u v : Fin n) : v.val ∈ nbr (l.map val2) u.val ↔ H.Adj u v := by
  rw [mem_nbr]
  constructor
  · rintro (m | m)
    · obtain ⟨a, b, a1, a2, ad⟩ := mem_vals h _ _ m
      rwa [Fin.ext a1, Fin.ext a2] at ad
    · obtain ⟨a, b, a1, a2, ad⟩ := mem_vals h _ _ m
      rw [Fin.ext a1, Fin.ext a2] at ad
      exact ad.symm
  · exact adj_mem h

lemma nbr_val {H : SimpleGraph (Fin n)} {l : List (Fin n × Fin n)} (h : IsEdgeListOf H l)
    (u : Fin n) {x : ℕ} (hx : x ∈ nbr (l.map val2) u.val) :
    ∃ v : Fin n, v.val = x ∧ H.Adj u v := by
  have : x < n := by
    rcases (mem_nbr _ _ _).1 hx with m | m
    · obtain ⟨_, b, _, a2, _⟩ := mem_vals h _ _ m
      rw [← a2]; exact b.isLt
    · obtain ⟨a, _, a1, _, _⟩ := mem_vals h _ _ m
      rw [← a1]; exact a.isLt
  exact ⟨⟨x, this⟩, rfl, (nbr_adj h u ⟨x, this⟩).1 hx⟩

lemma nbr_nodup (es : List (ℕ × ℕ)) (h1 : ∀ e ∈ es, e.1 ≠ e.2)
    (h2 : (es.map fun e => s(e.1, e.2)).Nodup) (v : ℕ) : (nbr es v).Nodup := by
  induction es using List.reverseRecOn generalizing v with
  | nil => simp [nbr, nbrFrom]
  | append_singleton es e ih =>
    obtain ⟨a, b⟩ := e
    have ab : a ≠ b := h1 (a, b) (by simp)
    rw [List.map_append, List.nodup_append] at h2
    have ih' := ih (fun e he => h1 e (List.mem_append_left _ he)) h2.1
    have no : s(a, b) ∉ es.map fun e => s(e.1, e.2) := fun c =>
      h2.2.2 _ c _ (by simp) rfl
    have n1 : b ∉ nbr es a := by
      intro c
      rcases (mem_nbr _ _ _).1 c with m | m
      · exact no (List.mem_map.2 ⟨_, m, rfl⟩)
      · exact no (List.mem_map.2 ⟨_, m, Sym2.eq_swap⟩)
    have n2 : a ∉ nbr es b := fun c => n1 ((nbr_symm _ _ _).1 c)
    unfold nbr at ih' n1 n2 ⊢
    rw [nbrFrom_snoc]
    unfold addEdge
    by_cases hb : v = b
    · subst hb
      rw [Function.update_self, Function.update_of_ne (Ne.symm ab)]
      exact List.nodup_cons.2 ⟨n2, ih' _⟩
    · rw [Function.update_of_ne hb]
      by_cases ha : v = a
      · subst ha
        rw [Function.update_self]
        exact List.nodup_cons.2 ⟨n1, ih' _⟩
      · rw [Function.update_of_ne ha]
        exact ih' _

lemma deg_eq {H : SimpleGraph (Fin n)} {l : List (Fin n × Fin n)} (h : IsEdgeListOf H l)
    (u : Fin n) : (nbr (l.map val2) u.val).length = deg H u := by
  have nd : (nbr (l.map val2) u.val).Nodup := by
    refine nbr_nodup _ ?_ ?_ _
    · intro e he
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 he
      intro c
      exact (h.1 p hp).ne (Fin.ext c)
    · have : ((l.map val2).map fun e => s(e.1, e.2)) =
          (l.map fun p => s(p.1, p.2)).map (Sym2.map Fin.val) := by
        rw [List.map_map, List.map_map]
        rfl
      rw [this]
      exact h.2.1.map (Sym2.map.injective Fin.val_injective)
  rw [← List.toFinset_card_of_nodup nd]
  unfold deg
  rw [← Finset.card_image_of_injective _ Fin.val_injective]
  congr 1
  ext x
  rw [List.mem_toFinset, Finset.mem_image]
  constructor
  · intro hx
    obtain ⟨v, rfl, a⟩ := nbr_val h u hx
    exact ⟨v, by simpa using a, rfl⟩
  · rintro ⟨v, hv, rfl⟩
    exact (nbr_adj h u v).2 (by simpa using hv)

/-! ## The setting -/

structure Setting (G F : SimpleGraph (Fin n)) (k : ℕ) (es fs : List (Fin n × Fin n))
    (lM : List (Molecule n)) (l𝓡 : List (List (Fin n))) (reg pc ent : ℕ → ℕ) (po : List ℕ)
    (T : Tab) (ord : List ℕ) : Prop where
  conn : G.Connected
  els : IsEdgeListOf G es
  tree : HasSpanningTreeLE G k
  forest : IsForestOf G F
  feas : Feasible k F
  fls : IsEdgeListOf F fs
  mnd : lM.Nodup
  mol : IsMolDecomp F lM.toFinset
  rnd : ∀ S ∈ l𝓡, S.Nodup
  rfam : (l𝓡.map List.toFinset).Nodup
  regs : IsRegionsOf G F k lM.toFinset (l𝓡.map List.toFinset).toFinset
  out : COut (dataOf k es fs lM l𝓡) reg pc ent po T ord

variable {G F : SimpleGraph (Fin n)} {k θ : ℕ} {es fs : List (Fin n × Fin n)}
  {lM : List (Molecule n)} {l𝓡 : List (List (Fin n))} {reg pc ent : ℕ → ℕ} {po : List ℕ}
  {T : Tab} {ord : List ℕ}

/-- The `j`-th region. -/
def Rg (l𝓡 : List (List (Fin n))) (j : ℕ) : Finset (Fin n) := (l𝓡.getD j []).toFinset

lemma Rg_eq {j : ℕ} (hj : j < l𝓡.length) : Rg l𝓡 j = (l𝓡[j]).toFinset := by
  simp [Rg, hj]

lemma mem_fam {R : Finset (Fin n)} :
    R ∈ (l𝓡.map List.toFinset).toFinset ↔ ∃ j, j < l𝓡.length ∧ R = Rg l𝓡 j := by
  rw [List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨S, hS, rfl⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hS
    exact ⟨j, hj, (Rg_eq hj).symm⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨_, List.getElem_mem hj, (Rg_eq hj).symm⟩

lemma fam_mem {j : ℕ} (hj : j < l𝓡.length) : Rg l𝓡 j ∈ (l𝓡.map List.toFinset).toFinset :=
  mem_fam.2 ⟨j, hj, rfl⟩

lemma Rg_inj (h : (l𝓡.map List.toFinset).Nodup) {i j : ℕ} (hi : i < l𝓡.length)
    (hj : j < l𝓡.length) (e : Rg l𝓡 i = Rg l𝓡 j) : i = j := by
  rw [Rg_eq hi, Rg_eq hj] at e
  have := (List.Nodup.getElem_inj_iff h (i := i) (j := j) (hi := by simpa using hi)
    (hj := by simpa using hj)).1 (by simpa using e)
  exact this

lemma rg_len : (dataOf k es fs lM l𝓡).rg.length = l𝓡.length := by simp [dataOf]

lemma mem_rg {j : ℕ} (hj : j < l𝓡.length) (v : Fin n) :
    v.val ∈ (dataOf k es fs lM l𝓡).rg[j]'(by rwa [rg_len]) ↔ v ∈ Rg l𝓡 j := by
  rw [Rg_eq hj, List.mem_toFinset]
  simp only [dataOf, List.getElem_map]
  exact List.mem_map_of_injective Fin.val_injective

lemma mem_rg_val {j : ℕ} (hj : j < l𝓡.length) {x : ℕ}
    (hx : x ∈ (dataOf k es fs lM l𝓡).rg[j]'(by rwa [rg_len])) :
    ∃ v : Fin n, v.val = x ∧ v ∈ Rg l𝓡 j := by
  have hx' := hx
  simp only [dataOf, List.getElem_map] at hx'
  obtain ⟨v, _, rfl⟩ := List.mem_map.1 hx'
  exact ⟨v, rfl, (mem_rg hj v).1 hx⟩

variable (s : Setting G F k es fs lM l𝓡 reg pc ent po T ord)

include s in
lemma rf : RegFacts F k lM.toFinset (l𝓡.map List.toFinset).toFinset :=
  regFacts s.forest.2 s.mol s.regs

include s in
lemma reg_mem {j : ℕ} (hj : j < l𝓡.length) {v : Fin n} (hv : v ∈ Rg l𝓡 j) :
    reg v.val = j + 1 :=
  s.out.code.of_mem j (by rwa [rg_len]) _ ((mem_rg hj v).2 hv)

include s in
lemma reg_ne {v : Fin n} (h : reg v.val ≠ 0) :
    ∃ j, j < l𝓡.length ∧ reg v.val = j + 1 ∧ v ∈ Rg l𝓡 j := by
  obtain ⟨j, hj, e, m⟩ := s.out.code.to_mem _ h
  have hj' : j < l𝓡.length := by rwa [rg_len] at hj
  exact ⟨j, hj', e, (mem_rg hj' v).1 m⟩

include s in
lemma rcov_iff (v : Fin n) : RCovered (l𝓡.map List.toFinset).toFinset v ↔ reg v.val ≠ 0 := by
  constructor
  · rintro ⟨R, hR, hv⟩
    obtain ⟨j, hj, rfl⟩ := mem_fam.1 hR
    rw [reg_mem s hj hv]; omega
  · intro h
    obtain ⟨j, hj, _, m⟩ := reg_ne s h
    exact ⟨_, fam_mem hj, m⟩

include s in
lemma Rg_disj {i j : ℕ} (hi : i < l𝓡.length) (hj : j < l𝓡.length) {v : Fin n}
    (h1 : v ∈ Rg l𝓡 i) (h2 : v ∈ Rg l𝓡 j) : i = j :=
  Rg_inj s.rfam hi hj ((rf s).disj _ (fam_mem hi) _ (fam_mem hj) v h1 h2)

/-! ## The forest search computes parents -/

include s in
lemma src_info {μ : Molecule n} (hμ : μ ∈ lM) :
    (src μ).val ∈ po ∧ pc (src μ).val = srcCode (molT μ) := by
  have := s.out.par.src (molT μ) (List.mem_map_of_mem (f := molT) hμ)
  rwa [molT_src] at this

include s in
lemma mem_po (v : Fin n) : v.val ∈ po ↔ pc v.val ≠ 0 := s.out.par.mem v.val v.isLt

include s in
lemma src_prop {μ : Molecule n} (hμ : μ ∈ lM) :
    Covered F lM.toFinset (src μ) ∧ src μ ∈ μ.verts F ∧
      ((pc (src μ).val = 1 ∧ μ = .special (src μ)) ∨
        ∃ p : Fin n, pc (src μ).val = p.val + 2 ∧ Par F lM.toFinset p (src μ)) := by
  have hm : μ ∈ lM.toFinset := List.mem_toFinset.2 hμ
  have mem : src μ ∈ μ.verts F := by
    cases μ <;> simp [src, Molecule.verts]
  refine ⟨⟨μ, hm, mem⟩, mem, ?_⟩
  have e := (src_info s hμ).2
  cases μ with
  | special r => exact Or.inl ⟨by simpa [molT, srcCode] using e, rfl⟩
  | normal x y =>
    refine Or.inr ⟨y, by simpa [molT, srcCode, src] using e, ?_⟩
    have ad : F.Adj x y := s.mol.1 _ hm
    refine ⟨ad.symm, ⟨_, hm, mem⟩, ?_⟩
    simp only [src] at mem ⊢
    rw [rho_eq s.mol hm mem]
    simp only [Molecule.root, SimpleGraph.dist_self, Nat.zero_add]
    exact SimpleGraph.dist_eq_one_iff_adj.2 ad

include s in
lemma vis_prop : ∀ i (hi : i < po.length) (v : Fin n), po[i] = v.val →
    Covered F lM.toFinset v ∧
      ((pc v.val = 1 ∧ Molecule.special v ∈ lM.toFinset) ∨
        ∃ p : Fin n, pc v.val = p.val + 2 ∧ Par F lM.toFinset p v) := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi v hv
    by_cases hs : ∃ μ ∈ lM, src μ = v
    · obtain ⟨μ, hμ, rfl⟩ := hs
      obtain ⟨c, _, h⟩ := src_prop s hμ
      refine ⟨c, h.imp (fun ⟨a, b⟩ => ⟨a, ?_⟩) id⟩
      rw [← b]; exact List.mem_toFinset.2 hμ
    have no : ∀ m ∈ (dataOf k es fs lM l𝓡).ms, m.2.1 ≠ po[i] := by
      intro m hm e
      obtain ⟨μ, hμ, rfl⟩ := List.mem_map.1 hm
      rw [molT_src, hv] at e
      exact hs ⟨μ, hμ, Fin.ext e⟩
    obtain ⟨j, hj, ji, nb, ne, e⟩ := s.out.par.other i hi no
    have ult : po[j] < n := s.out.par.lt _ (List.getElem_mem hj)
    obtain ⟨u, hu⟩ : ∃ u : Fin n, po[j] = u.val := ⟨⟨_, ult⟩, rfl⟩
    rw [hv, hu] at nb ne e
    have ad : F.Adj u v := (nbr_adj s.fls u v).1 nb
    obtain ⟨cu, hcu⟩ := ih j ji hj u hu
    obtain ⟨μ, hμ, humem⟩ := cu
    have rt : F.Reachable u μ.root := reach_root (s.mol.1 μ hμ) humem
    have far : F.dist v μ.root = F.dist u μ.root + 1 := by
      rcases adj_dist s.forest.2 ad rt with h | h
      swap
      · exact h.symm
      exfalso
      rcases hcu with ⟨_, sp⟩ | ⟨p, ep, par⟩
      · have : μ = .special u :=
          mol_unique s.mol hμ sp humem (by simp [Molecule.verts])
        rw [this] at h
        simp [Molecule.root] at h
      · have e2 := par.2.2
        rw [rho_eq s.mol hμ humem] at e2
        have : p = v := par_unique s.forest.2 par.1 ad.symm rt e2 h.symm
        rw [this] at ep
        exact ne ep.symm
    have vm : v ∈ μ.verts F := child_mem s.forest.2 s.mol hμ humem ad far
    refine ⟨⟨μ, hμ, vm⟩, Or.inr ⟨u, e, ?_⟩⟩
    refine ⟨ad, ⟨μ, hμ, vm⟩, ?_⟩
    rw [rho_eq s.mol hμ vm]
    exact far

include s in
lemma vis_of_po {v : Fin n} (h : v.val ∈ po) :
    Covered F lM.toFinset v ∧
      ((pc v.val = 1 ∧ Molecule.special v ∈ lM.toFinset) ∨
        ∃ p : Fin n, pc v.val = p.val + 2 ∧ Par F lM.toFinset p v) := by
  obtain ⟨i, hi, e⟩ := List.mem_iff_getElem.1 h
  exact vis_prop s i hi v e

include s in
lemma cov_po {μ : Molecule n} (hμ : μ ∈ lM) : ∀ d (v : Fin n), F.dist v μ.root = d →
    v ∈ μ.verts F → v.val ∈ po := by
  have hm : μ ∈ lM.toFinset := List.mem_toFinset.2 hμ
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro v hd hv
    by_cases hs : v = src μ
    · rw [hs]; exact (src_info s hμ).1
    have rt : F.Reachable v μ.root := reach_root (s.mol.1 μ hm) hv
    have vr : v ≠ μ.root := by
      intro c
      cases μ with
      | special r => exact hs (by simpa [src, Molecule.root] using c)
      | normal x y =>
        simp only [Molecule.root] at c
        exact s.mol.2.2 x y hm _ hm (c ▸ hv)
    obtain ⟨q, hq, hql⟩ := rt.exists_path_of_dist
    have : ∃ p : Fin n, F.Adj p v ∧ F.dist v μ.root = F.dist p μ.root + 1 := by
      cases q with
      | nil => exact (vr rfl).elim
      | @cons _ w _ h q' =>
        refine ⟨w, h.symm, ?_⟩
        have h1 : F.dist w μ.root ≤ q'.length := SimpleGraph.dist_le q'
        rw [SimpleGraph.Walk.length_cons] at hql
        rcases adj_dist s.forest.2 h rt with e | e <;> omega
    obtain ⟨p, pa, pd⟩ := this
    have pm : p ∈ μ.verts F := by
      by_contra c
      cases μ with
      | special r =>
        apply c
        simp [Molecule.verts] at hv ⊢
        exact hv.trans pa.symm.reachable
      | normal x y =>
        exact hs (normal_closed s.forest.2 s.mol hm hv pa.symm c).1
    have pv := ih (F.dist p μ.root) (by omega) p rfl pm
    have pne : v.val + 2 ≠ pc p.val := by
      intro c
      obtain ⟨_, h⟩ := vis_of_po s pv
      rcases h with ⟨e, _⟩ | ⟨g, eg, par⟩
      · omega
      have : g = v := Fin.ext (by omega)
      have e2 := par.2.2
      rw [rho_eq s.mol hm pm, this] at e2
      omega
    have := s.out.par.closed p.val pv v.val ((nbr_adj s.fls p v).2 pa) pne
    exact (mem_po s v).2 this

include s in
lemma par_iff (X c : Fin n) : pc c.val = X.val + 2 ↔ Par F lM.toFinset X c := by
  constructor
  · intro e
    have : c.val ∈ po := (mem_po s c).2 (by omega)
    obtain ⟨_, h⟩ := vis_of_po s this
    rcases h with ⟨e1, _⟩ | ⟨p, ep, par⟩
    · omega
    have : p = X := Fin.ext (by omega)
    rwa [this] at par
  · intro par
    obtain ⟨μ, hμ, hc⟩ := par.2.1
    have c_po := cov_po s (List.mem_toFinset.1 hμ) _ c rfl hc
    obtain ⟨_, h⟩ := vis_of_po s c_po
    rcases h with ⟨_, sp⟩ | ⟨p, ep, par'⟩
    · exfalso
      have e2 := par.2.2
      rw [rho_eq s.mol sp (by simp [Molecule.verts])] at e2
      simp [Molecule.root] at e2
    · rw [ep, par_uniq s.forest.2 s.mol par par']

include s in
lemma child_iff (X c : Fin n) : IsChild F lM.toFinset X c ↔ Par F lM.toFinset X c := by
  constructor
  swap
  · intro h
    exact ⟨h.1, par_below s.mol h⟩
  rintro ⟨ad, μ, hμ, hc, ne, hp⟩
  refine ⟨ad, ⟨μ, hμ, hc⟩, ?_⟩
  rw [rho_eq s.mol hμ hc]
  have rt : F.Reachable c μ.root := reach_root (s.mol.1 μ hμ) hc
  rcases adj_dist s.forest.2 ad.symm rt with h | h
  · omega
  exfalso
  obtain ⟨q, hq, hXq⟩ := mem_pathVerts.1 hp
  have h1 := path_len s.forest.2 hq
  have h2 := path_len s.forest.2 (hq.dropUntil hXq)
  have h3 := q.length_dropUntil_le_length hXq
  omega

include s in
lemma inL_not_reg {X : Fin n} (h : InL F lM.toFinset (l𝓡.map List.toFinset).toFinset X) :
    reg X.val = 0 := by
  by_contra c
  have rc := (rcov_iff s X).2 c
  rcases h with h | ⟨x, hx⟩
  · exact h.2 rc
  obtain ⟨R, hR, hXR⟩ := rc
  obtain ⟨μ, hμ, sub⟩ := (rf s).mol R hR
  exact s.mol.2.2 x X hx μ hμ (sub hXR)

include s in
lemma par_inL {X c : Fin n} (h : Par F lM.toFinset X c) (hX : reg X.val = 0) :
    InL F lM.toFinset (l𝓡.map List.toFinset).toFinset X := by
  by_cases cv : Covered F lM.toFinset X
  · exact Or.inl ⟨cv, fun r => (rcov_iff s X).1 r hX⟩
  right
  obtain ⟨μ, hμ, hc⟩ := h.2.1
  have nX : X ∉ μ.verts F := fun m => cv ⟨μ, hμ, m⟩
  cases μ with
  | special r =>
    exfalso
    apply nX
    simp [Molecule.verts] at hc ⊢
    exact hc.trans h.1.symm.reachable
  | normal x y =>
    have := (normal_closed s.forest.2 s.mol hμ hc h.1.symm nX).2
    exact ⟨x, this ▸ hμ⟩

/-! ## Paths from the search tables -/

/-- The rank of a vertex of the path-encoding graph along search paths. -/
def Rk (l𝓡 : List (List (Fin n))) (T : Tab) (x : EncVtx n) (r : ℕ) : Prop :=
  (∃ v : Fin n, x = .minusNode v ∧ r = T.dist v.val) ∨
  (∃ j, j < l𝓡.length ∧ x = .minusRegion (Rg l𝓡 j) ∧ r = T.dist (n + j)) ∨
  (((∃ u, x = .plusNode u) ∨ (∃ L, x = .plusRegion L)) ∧ r = 1) ∨
  (x = .t ∧ r = 0)

include s in
lemma Rk_fun {x : EncVtx n} {r r' : ℕ} (h : Rk l𝓡 T x r) (h' : Rk l𝓡 T x r') : r = r' := by
  rcases h with ⟨v, e, hr⟩ | ⟨j, hj, e, hr⟩ | ⟨e, hr⟩ | ⟨e, hr⟩
  · subst e
    rcases h' with ⟨v', e', hr'⟩ | ⟨j', _, e', _⟩ | ⟨⟨u, e'⟩ | ⟨u, e'⟩, _⟩ | ⟨e', _⟩ <;>
      cases e'
    omega
  · subst e
    rcases h' with ⟨v', e', _⟩ | ⟨j', hj', e', hr'⟩ | ⟨⟨u, e'⟩ | ⟨u, e'⟩, _⟩ | ⟨e', _⟩
    · cases e'
    · injection e' with e'
      rw [Rg_inj s.rfam hj hj' e'] at hr
      omega
    all_goals cases e'
  · rcases e with ⟨u, e⟩ | ⟨u, e⟩ <;> subst e <;>
      rcases h' with ⟨v', e', _⟩ | ⟨j', _, e', _⟩ | ⟨_, hr'⟩ | ⟨e', _⟩ <;>
      first | (cases e'; done) | omega
  · subst e
    rcases h' with ⟨v', e', _⟩ | ⟨j', _, e', _⟩ | ⟨⟨u, e'⟩ | ⟨u, e'⟩, _⟩ | ⟨_, hr'⟩ <;>
      first | (cases e'; done) | omega

def ob (l𝓡 : List (List (Fin n))) (o : ℕ) : EncVtx n :=
  if h : o < n then .minusNode ⟨o, h⟩ else .minusRegion (Rg l𝓡 (o - n))

def TrOK (G F : SimpleGraph (Fin n)) (k : ℕ) (tr : Finset (Fin n) × EncVtx n)
    (wz : Fin n × Fin n) : Prop :=
  wz.1 ∈ tr.1 ∧ wz.2 ∉ tr.1 ∧ G.Adj wz.1 wz.2 ∧
    (tr.2 = .minusNode wz.2 ∨ tr.2 = .plusNode wz.2 ∨
      ∃ L, tr.2 = .plusRegion L ∧ wz.2 ∈ L ∧ Saturated k F wz.2)

lemma tr_region (R : Finset (Fin n)) (b : EncVtx n) (l : List (EncVtx n)) :
    transitions (.minusRegion R :: b :: l) = (R, b) :: transitions (b :: l) := rfl

lemma tr_node (v : Fin n) (l : List (EncVtx n)) :
    transitions (.minusNode v :: l) = transitions l := by
  cases l <;> rfl

lemma tr_s (l : List (EncVtx n)) : transitions (.s :: l) = transitions l := by
  cases l <;> rfl

structure PathOK (G F : SimpleGraph (Fin n)) (k θ : ℕ) (lM : List (Molecule n))
    (l𝓡 : List (List (Fin n))) (T : Tab) (d : ℕ) (x : EncVtx n) (W : List (ℕ × ℕ))
    (p : List (EncVtx n)) (cw : List (Fin n × Fin n)) : Prop where
  head : p.head? = some x
  last : p.getLast? = some .t
  arcs : p.IsChain fun a b => 0 < encCap G F k θ lM.toFinset (l𝓡.map List.toFinset).toFinset a b
  nodup : p.Nodup
  rank : ∀ y ∈ p, ∃ r ≤ d, Rk l𝓡 T y r
  walk : cw.map val2 = W
  tr : List.Forall₂ (TrOK G F k) (transitions p) cw

include s in
lemma PathOK.cons {d d' : ℕ} {x y : EncVtx n} {W : List (ℕ × ℕ)} {p : List (EncVtx n)}
    {cw : List (Fin n × Fin n)} (h : PathOK G F k θ lM l𝓡 T d y W p cw)
    (arc : 0 < encCap G F k θ lM.toFinset (l𝓡.map List.toFinset).toFinset x y)
    (rk : Rk l𝓡 T x d') (lt : d < d') {W' : List (ℕ × ℕ)} {cw' : List (Fin n × Fin n)}
    (hw : cw'.map val2 = W') (htr : List.Forall₂ (TrOK G F k) (transitions (x :: p)) cw') :
    PathOK G F k θ lM l𝓡 T d' x W' (x :: p) cw' := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, hw, htr⟩
  · rw [List.getLast?_cons, h.last]; rfl
  · refine List.isChain_cons.2 ⟨?_, h.arcs⟩
    intro z hz
    rw [h.head] at hz
    cases hz
    exact arc
  · refine List.nodup_cons.2 ⟨fun m => ?_, h.nodup⟩
    obtain ⟨r, hr, k'⟩ := h.rank x m
    have := Rk_fun s rk k'
    omega
  · intro z hz
    rcases List.mem_cons.1 hz with rfl | hz
    · exact ⟨d', le_rfl, rk⟩
    · obtain ⟨r, hr, k'⟩ := h.rank z hz
      exact ⟨r, by omega, k'⟩

include s in
lemma path_exists (hθ : 1 ≤ θ) : ∀ d o, o ∈ ord → T.dist o = d → ∀ f, d ≤ f →
    ∃ p cw, PathOK G F k θ lM l𝓡 T d (ob l𝓡 o) (walk (dataOf k es fs lM l𝓡) reg T f o) p cw := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro o ho hd f hf
    have cert := s.out.cert
    have two := cert.two o ho
    have olt := cert.lt o ho
    have Dn : (dataOf k es fs lM l𝓡).n = n := rfl
    rw [Dn, rg_len] at olt
    obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    by_cases hn : n ≤ o
    · -- a region
      obtain ⟨j, rfl⟩ : ∃ j, o = n + j := ⟨o - n, by omega⟩
      have hj : j < l𝓡.length := by omega
      have hob : ob l𝓡 (n + j) = .minusRegion (Rg l𝓡 j) := by
        unfold ob
        rw [dif_neg (by omega), Nat.add_sub_cancel_left]
      have hR := fam_mem (l𝓡 := l𝓡) hj
      obtain ⟨w1, w2, w3⟩ := cert.snd_reg j (by rwa [rg_len]) ho
      obtain ⟨w, ew, wR⟩ := mem_rg_val (k := k) (es := es) (fs := fs) (lM := lM) hj w1
      rw [← ew] at w2
      obtain ⟨z, ez, ad⟩ := nbr_val s.els w w2
      rw [← ew, ← ez] at w3
      have regw := reg_mem s hj wR
      have wk : walk (dataOf k es fs lM l𝓡) reg T (f' + 1) (n + j) =
          (w.val, z.val) :: (if d ≤ 2 then [] else walk (dataOf k es fs lM l𝓡) reg T f' z.val) := by
        rw [walk, if_pos (by rw [Dn]; omega), Dn, Nat.add_sub_cancel_left, ← ew, ← ez, hd]
      have rkR : Rk l𝓡 T (.minusRegion (Rg l𝓡 j)) d :=
        Or.inr (Or.inl ⟨j, hj, rfl, hd.symm⟩)
      rw [hob, wk]
      rcases w3 with ⟨d2, term⟩ | ⟨rz, zo, dz, d3⟩
      · change T.dist (n + j) = 2 at d2
        have d2' : d = 2 := by omega
        rw [if_pos (by omega)]
        obtain ⟨t1, t2, t3⟩ := term
        have zR : z ∉ Rg l𝓡 j := fun m => t2 (by rw [reg_mem s hj m, regw])
        have degz : (dataOf k es fs lM l𝓡).deg z.val = deg F z := deg_eq s.fls z
        have finish : ∀ y : EncVtx n,
            0 < encCap G F k θ lM.toFinset (l𝓡.map List.toFinset).toFinset
              (.minusRegion (Rg l𝓡 j)) y →
            0 < encCap G F k θ lM.toFinset (l𝓡.map List.toFinset).toFinset y .t →
            Rk l𝓡 T y 1 → TrOK G F k (Rg l𝓡 j, y) (w, z) →
            ∃ p cw, PathOK G F k θ lM l𝓡 T d (.minusRegion (Rg l𝓡 j)) [(w.val, z.val)] p cw := by
          intro y a1 a2 ry tr
          have pt : PathOK G F k θ lM l𝓡 T 0 .t [] [.t] [] := by
            refine ⟨rfl, rfl, List.isChain_singleton _, List.nodup_singleton _, ?_, rfl,
              List.Forall₂.nil⟩
            intro x hx
            rw [List.mem_singleton] at hx
            exact ⟨0, le_rfl, Or.inr (Or.inr (Or.inr ⟨hx, rfl⟩))⟩
          have ytr : transitions (y :: [EncVtx.t]) = [] := by
            rcases ry with ⟨v, e, _⟩ | ⟨i, _, e, _⟩ | ⟨⟨u, e⟩ | ⟨u, e⟩, _⟩ | ⟨_, c⟩
            · subst e; exact tr_node _ _
            · exfalso
              subst e
              simp [encCap] at a2
            · subst e; rfl
            · subst e; rfl
            · omega
          have py : PathOK G F k θ lM l𝓡 T 1 y [] [y, .t] [] :=
            pt.cons s a2 ry (by omega) rfl (by rw [ytr]; exact List.Forall₂.nil)
          refine ⟨_, [(w, z)], py.cons s a1 rkR (by omega) rfl ?_⟩
          rw [tr_region, ytr]
          exact List.Forall₂.cons tr List.Forall₂.nil
        by_cases sl : Slack k F z
        · refine finish (.plusNode z) ?_ ?_ (Or.inr (Or.inr (Or.inl ⟨Or.inl ⟨z, rfl⟩, rfl⟩)))
            ⟨wR, zR, ad, Or.inr (Or.inl rfl)⟩
          · simp only [encCap]
            rw [if_pos ⟨hR, w, wR, zR, ad, sl⟩]; omega
          · have sl' : deg F z ≤ k := sl
            simp only [encCap]
            rw [if_pos sl]
            split <;> omega
        · have rz : reg z.val ≠ 0 := by
            rcases t3 with h | h
            · rw [degz] at h
              exact (sl h).elim
            · exact h
          obtain ⟨i, hi, _, zi⟩ := reg_ne s rz
          have sat : Saturated k F z := by
            have := s.feas z
            unfold Slack at sl
            unfold Saturated
            omega
          refine finish (.plusRegion (Rg l𝓡 i)) ?_ ?_
            (Or.inr (Or.inr (Or.inl ⟨Or.inr ⟨_, rfl⟩, rfl⟩)))
            ⟨wR, zR, ad, Or.inr (Or.inr ⟨_, rfl, zi, sat⟩)⟩
          · simp only [encCap]
            rw [if_pos ⟨hR, fam_mem hi, w, wR, z, zi, zR, ad, sat⟩]; omega
          · simp only [encCap]
            rw [if_pos (fam_mem hi)]; omega
      · change T.dist (n + j) = T.dist z.val + 1 at dz
        change 3 ≤ T.dist (n + j) at d3
        rw [if_neg (by omega)]
        have zR : z ∉ Rg l𝓡 j := fun m => by
          rw [reg_mem s hj m] at rz
          omega
        have dz' : T.dist z.val + 1 = d := by omega
        obtain ⟨p, cw, h⟩ := ih (T.dist z.val) (by omega) z.val zo rfl f' (by omega)
        have hz : ob l𝓡 z.val = .minusNode z := by
          unfold ob; rw [dif_pos z.isLt]
        rw [hz] at h
        have arc : 0 < encCap G F k θ lM.toFinset (l𝓡.map List.toFinset).toFinset
            (.minusRegion (Rg l𝓡 j)) (.minusNode z) := by
          simp only [encCap]
          rw [if_pos ⟨hR, fun r => (rcov_iff s z).1 r rz, w, wR, zR, ad⟩]; omega
        refine ⟨_, (w, z) :: cw, h.cons s arc rkR (by omega)
          (by rw [List.map_cons, h.walk]; rfl) ?_⟩
        have : ∃ l, p = .minusNode z :: l := by
          have := h.head
          cases p with
          | nil => simp at this
          | cons a l =>
            simp only [List.head?_cons, Option.some.injEq] at this
            exact ⟨l, by rw [this]⟩
        obtain ⟨l, el⟩ := this
        have t := h.tr
        rw [el] at t ⊢
        rw [tr_region]
        exact List.Forall₂.cons ⟨wR, zR, ad, Or.inl rfl⟩ t
    · -- a node
      have olt' : o < n := by omega
      obtain ⟨v, rfl⟩ : ∃ v : Fin n, o = v.val := ⟨⟨o, olt'⟩, rfl⟩
      obtain ⟨rv, dlt, epc, oo, dd⟩ := cert.snd_node v.val v.isLt ho
      obtain ⟨c, ec⟩ : ∃ c : Fin n, T.down v.val = c.val := ⟨⟨_, dlt⟩, rfl⟩
      rw [ec] at epc oo dd
      have par : Par F lM.toFinset v c := (par_iff s v c).1 epc
      have inl := par_inL s par rv
      have child := (child_iff s v c).2 par
      have Dn' : (dataOf k es fs lM l𝓡).n = n := rfl
      rw [Dn'] at oo dd
      have wk : walk (dataOf k es fs lM l𝓡) reg T (f' + 1) v.val =
          walk (dataOf k es fs lM l𝓡) reg T f' (obj n reg c.val) := by
        rw [walk, if_neg (by rw [Dn]; omega), ec]
        rfl
      have hv : ob l𝓡 v.val = .minusNode v := by
        unfold ob; rw [dif_pos v.isLt]
      obtain ⟨p, cw, h⟩ := ih (T.dist (obj n reg c.val)) (by omega) _ oo rfl f' (by omega)
      have rkv : Rk l𝓡 T (.minusNode v) d := Or.inl ⟨v, rfl, hd.symm⟩
      have arc : 0 < encCap G F k θ lM.toFinset (l𝓡.map List.toFinset).toFinset
          (.minusNode v) (ob l𝓡 (obj n reg c.val)) := by
        by_cases rc : reg c.val = 0
        · have : ob l𝓡 (obj n reg c.val) = .minusNode c := by
            unfold obj; rw [if_pos rc]; unfold ob; rw [dif_pos c.isLt]
          rw [this]
          simp only [encCap]
          rw [if_pos ⟨inl, fun r => (rcov_iff s c).1 r rc, child⟩]; omega
        · obtain ⟨i, hi, ei, ci⟩ := reg_ne s rc
          have : ob l𝓡 (obj n reg c.val) = .minusRegion (Rg l𝓡 i) := by
            unfold obj; rw [if_neg rc]; unfold ob
            rw [dif_neg (by omega), show n + reg c.val - 1 - n = i by omega]
          rw [this]
          simp only [encCap]
          rw [if_pos ⟨inl, fam_mem hi, c, ci, child⟩]; omega
      rw [hv, wk]
      refine ⟨_, cw, h.cons s arc rkv (by omega) h.walk ?_⟩
      rw [tr_node]
      exact h.tr

/-! ## Chains -/

include s in
lemma chain_exists (hθ : 1 ≤ θ) {j : ℕ} (hj : j < l𝓡.length) (he : ent j = 1)
    (ho : n + j ∈ ord) :
    ∃ A : Chain n, IsAugmentingChain G F k lM.toFinset (l𝓡.map List.toFinset).toFinset A ∧
      encChain A = (chainCode (chainOf (dataOf k es fs lM l𝓡) reg T (n + j))).map
        (fun x : ℕ => (x : ℤ)) ∧
      ∃ w ∈ Rg l𝓡 j, A.ws.head? = some w := by
  obtain ⟨p, cw, h⟩ := path_exists s hθ _ (n + j) ho rfl _ le_rfl
  have hob : ob l𝓡 (n + j) = .minusRegion (Rg l𝓡 j) := by
    unfold ob
    rw [dif_neg (by omega), Nat.add_sub_cancel_left]
  rw [hob] at h
  have hR := fam_mem (l𝓡 := l𝓡) hj
  have root : ∃ r, Molecule.special r ∈ lM.toFinset ∧ r ∈ Rg l𝓡 j := by
    have := (s.out.ent j (by rwa [rg_len])).1 he
    obtain ⟨hj', m, hm, m1, mem⟩ := this
    obtain ⟨μ, hμ, rfl⟩ := List.mem_map.1 hm
    cases μ with
    | normal x y => exact (m1 rfl).elim
    | special r =>
      exact ⟨r, List.mem_toFinset.2 hμ, (mem_rg hj r).1 mem⟩
  have arc : 0 < encCap G F k θ lM.toFinset (l𝓡.map List.toFinset).toFinset
      .s (.minusRegion (Rg l𝓡 j)) := by
    simp only [encCap]
    rw [if_pos ⟨hR, root⟩]; omega
  have simple : IsSimpleSTPath G F k θ lM.toFinset (l𝓡.map List.toFinset).toFinset
      (.s :: p) := by
    refine ⟨rfl, ?_, ?_, ?_⟩
    · rw [List.getLast?_cons, h.last]; rfl
    · refine List.nodup_cons.2 ⟨fun m => ?_, h.nodup⟩
      obtain ⟨r, _, rk⟩ := h.rank _ m
      rcases rk with ⟨v, e, _⟩ | ⟨i, _, e, _⟩ | ⟨⟨u, e⟩ | ⟨u, e⟩, _⟩ | ⟨e, _⟩ <;> cases e
    · refine List.isChain_cons.2 ⟨?_, h.arcs⟩
      intro z hz
      rw [h.head] at hz
      cases hz
      exact arc
  obtain ⟨_, aug⟩ := lemma_16_5 n G k θ F lM.toFinset (l𝓡.map List.toFinset).toFinset s.conn
    s.tree s.forest s.feas s.mol s.regs _ simple
  have lens := h.tr.length_eq
  have ro : ReadOff G F k (.s :: p) ⟨cw.map Prod.fst, cw.map Prod.snd⟩ := by
    refine ⟨by rw [tr_s]; simp [lens], by rw [tr_s]; simp [lens], ?_⟩
    intro i R b w z hi hw hz
    rw [tr_s] at hi
    simp only [List.getElem?_map] at hw hz
    obtain ⟨c, hc, cw'⟩ := Option.map_eq_some_iff.1 hw
    rw [hc] at hz
    simp only [Option.map_some, Option.some.injEq] at hz
    obtain ⟨i1, e1⟩ := List.getElem?_eq_some_iff.1 hi
    obtain ⟨i2, e2⟩ := List.getElem?_eq_some_iff.1 hc
    have := h.tr.get i1 i2
    simp only [List.get_eq_getElem, e1, e2] at this
    subst cw' hz
    exact this
  refine ⟨_, aug _ ro, ?_, ?_⟩
  · have e : chainOf (dataOf k es fs lM l𝓡) reg T (n + j) = cw.map val2 := h.walk.symm
    rw [e]
    simp [encChain, chainCode, val2, List.map_append, List.map_map, Function.comp_def]
  · have : transitions p ≠ [] := by
      have a := h.arcs
      have hd := h.head
      have lst := h.last
      cases p with
      | nil => simp at hd
      | cons x l =>
        simp only [List.head?_cons, Option.some.injEq] at hd
        subst hd
        cases l with
        | nil => simp at lst
        | cons y l' => rw [tr_region]; simp
    obtain ⟨tr0, trs, etr⟩ := List.exists_cons_of_ne_nil this
    have ft := h.tr
    rw [etr] at ft
    cases ft with
    | @cons a c l1 l2 ok rest =>
      refine ⟨c.1, ?_, rfl⟩
      have : tr0.1 = Rg l𝓡 j := by
        have hd := h.head
        have lst := h.last
        cases p with
        | nil => simp at hd
        | cons x l =>
          simp only [List.head?_cons, Option.some.injEq] at hd
          subst hd
          cases l with
          | nil => simp at lst
          | cons y l' =>
            rw [tr_region] at etr
            injection etr with etr _
            rw [← etr]
      rw [← this]; exact ok.1

end MinDegST.AddOne.L161
end

section
set_option autoImplicit false

open Classical

namespace MinDegST.AddOne.L161

open MinDegST.Enc MinDegST.AddOne.Dev.L169

variable {n : ℕ} {G F : SimpleGraph (Fin n)} {k θ : ℕ} {es fs : List (Fin n × Fin n)}
  {lM : List (Molecule n)} {l𝓡 : List (List (Fin n))} {reg pc ent : ℕ → ℕ} {po : List ℕ}
  {T : Tab} {ord : List ℕ}

/-! ## Potential -/

/-- The truncated distance. -/
def dd (L d : ℕ) : ℕ := if d = 0 then L else min d L

noncomputable def idx (l𝓡 : List (List (Fin n))) (R : Finset (Fin n)) : ℕ :=
  if h : ∃ j, j < l𝓡.length ∧ R = Rg l𝓡 j then Classical.choose h else 0

noncomputable def pot (l𝓡 : List (List (Fin n))) (T : Tab) (L : ℕ) : EncVtx n → ℕ
  | .s => L
  | .t => 0
  | .minusNode v => dd L (T.dist v.val)
  | .minusRegion R => dd L (T.dist (n + idx l𝓡 R))
  | .plusNode _ => 1
  | .plusRegion _ => 1

lemma dd_step {L a b : ℕ} (h : b ≠ 0 → a ≠ 0 ∧ a ≤ b + 1) : dd L a ≤ dd L b + 1 := by
  unfold dd
  by_cases hb : b = 0
  · rw [if_pos hb]; split <;> omega
  · obtain ⟨ha, hab⟩ := h hb
    rw [if_neg hb, if_neg ha]; omega

variable (s : Setting G F k es fs lM l𝓡 reg pc ent po T ord)

include s in
lemma idx_eq {j : ℕ} (hj : j < l𝓡.length) : idx l𝓡 (Rg l𝓡 j) = j := by
  have h : ∃ i, i < l𝓡.length ∧ Rg l𝓡 j = Rg l𝓡 i := ⟨j, hj, rfl⟩
  unfold idx
  rw [dif_pos h]
  have := Classical.choose_spec h
  exact (Rg_inj s.rfam hj this.1 this.2).symm

include s in
lemma arc_pot (L : ℕ) (a b : EncVtx n)
    (h : 0 < encCap G F k θ lM.toFinset (l𝓡.map List.toFinset).toFinset a b) (ha : a ≠ .s) :
    pot l𝓡 T L a ≤ pot l𝓡 T L b + 1 := by
  have cert := s.out.cert
  have Dn : (dataOf k es fs lM l𝓡).n = n := rfl
  have dis : ∀ {j}, j < l𝓡.length → ∀ {w : Fin n}, w ∈ Rg l𝓡 j → reg w.val = j + 1 :=
    fun hj _ hw => reg_mem s hj hw
  have par : ∀ X c : Fin n, InL F lM.toFinset (l𝓡.map List.toFinset).toFinset X →
      IsChild F lM.toFinset X c → T.dist (obj n reg c.val) ≠ 0 →
      T.dist X.val ≠ 0 ∧ T.dist X.val ≤ T.dist (obj n reg c.val) + 1 := by
    intro X c inl ch
    exact cert.c_par c.val c.isLt X.val X.isLt ((par_iff s X c).2 ((child_iff s X c).1 ch))
      (inL_not_reg s inl)
  have nbr' : ∀ (w z : Fin n), G.Adj w z → z.val ∈ nbr (dataOf k es fs lM l𝓡).es w.val :=
    fun w z ad => (nbr_adj s.els w z).2 ad
  have term : ∀ (j : ℕ), j < l𝓡.length → ∀ (w z : Fin n), w ∈ Rg l𝓡 j → z ∉ Rg l𝓡 j →
      G.Adj w z → (Slack k F z ∨ reg z.val ≠ 0) → dd L (T.dist (n + j)) ≤ 2 := by
    intro j hj w z wR zR ad sl
    have regw := dis hj wR
    have t : Term (dataOf k es fs lM l𝓡) reg w.val z.val := by
      refine ⟨by omega, fun c => zR ?_, ?_⟩
      · obtain ⟨i, hi, ei, zi⟩ := reg_ne s (v := z) (by omega)
        have : i = j := by omega
        exact this ▸ zi
      · refine sl.imp (fun h => ?_) id
        have : (dataOf k es fs lM l𝓡).deg z.val = deg F z := deg_eq s.fls z
        rw [this]; exact h
    have := cert.c_term w.val w.isLt z.val (nbr' w z ad) t
    rw [Dn, regw, show n + (j + 1) - 1 = n + j by omega] at this
    unfold dd
    rw [if_neg this.1]; omega
  cases a with
  | s => exact (ha rfl).elim
  | t => cases b <;> simp [encCap] at h
  | minusNode X =>
    cases b with
    | minusNode c =>
      simp only [encCap] at h
      split at h
      case isFalse => omega
      case isTrue hc =>
        obtain ⟨inl, nr, ch⟩ := hc
        have rc : reg c.val = 0 := by
          by_contra c'; exact nr ((rcov_iff s c).2 c')
        refine dd_step (fun hb => ?_)
        have := par X c inl ch
        unfold obj at this
        rw [if_pos rc] at this
        exact this hb
    | minusRegion R =>
      simp only [encCap] at h
      split at h
      case isFalse => omega
      case isTrue hc =>
        obtain ⟨inl, hR, c, cR, ch⟩ := hc
        obtain ⟨j, hj, rfl⟩ := mem_fam.1 hR
        have rc := dis hj cR
        have e : obj n reg c.val = n + j := by
          unfold obj; rw [if_neg (by omega)]; omega
        show dd L (T.dist X.val) ≤ dd L (T.dist (n + idx l𝓡 (Rg l𝓡 j))) + 1
        rw [idx_eq s hj]
        refine dd_step (fun hb => ?_)
        have := par X c inl ch
        rw [e] at this
        exact this hb
    | s => simp [encCap] at h
    | t => simp [encCap] at h
    | plusNode z => simp [encCap] at h
    | plusRegion z => simp [encCap] at h
  | minusRegion R =>
    cases b with
    | minusNode z =>
      simp only [encCap] at h
      split at h
      case isFalse => omega
      case isTrue hc =>
        obtain ⟨hR, nr, w, wR, zR, ad⟩ := hc
        obtain ⟨j, hj, rfl⟩ := mem_fam.1 hR
        have rz : reg z.val = 0 := by
          by_contra c'; exact nr ((rcov_iff s z).2 c')
        have regw := dis hj wR
        show dd L (T.dist (n + idx l𝓡 (Rg l𝓡 j))) ≤ dd L (T.dist z.val) + 1
        rw [idx_eq s hj]
        refine dd_step (fun hb => ?_)
        have := cert.c_nbr z.val z.isLt rz hb w.val ((nbr_adj s.els z w).2 ad.symm) (by omega)
        rwa [Dn, regw, show n + (j + 1) - 1 = n + j by omega] at this
    | plusRegion Q =>
      simp only [encCap] at h
      split at h
      case isFalse => omega
      case isTrue hc =>
        obtain ⟨hR, hQ, w, wR, z, zQ, zR, ad, _⟩ := hc
        obtain ⟨j, hj, rfl⟩ := mem_fam.1 hR
        show dd L (T.dist (n + idx l𝓡 (Rg l𝓡 j))) ≤ 1 + 1
        rw [idx_eq s hj]
        exact term j hj w z wR zR ad (Or.inr ((rcov_iff s z).1 ⟨Q, hQ, zQ⟩))
    | plusNode z =>
      simp only [encCap] at h
      split at h
      case isFalse => omega
      case isTrue hc =>
        obtain ⟨hR, w, wR, zR, ad, sl⟩ := hc
        obtain ⟨j, hj, rfl⟩ := mem_fam.1 hR
        show dd L (T.dist (n + idx l𝓡 (Rg l𝓡 j))) ≤ 1 + 1
        rw [idx_eq s hj]
        exact term j hj w z wR zR ad (Or.inl sl)
    | s => simp [encCap] at h
    | t => simp [encCap] at h
    | minusRegion z => simp [encCap] at h
  | plusNode u =>
    cases b with
    | t => exact le_rfl
    | _ => simp [encCap] at h
  | plusRegion u =>
    cases b with
    | t => exact le_rfl
    | _ => simp [encCap] at h

/-! ## The flow -/

lemma flow_identity {α : Type} [DecidableEq α] (V : Finset α) (φ : α → α → ℝ) (h : α → ℝ) :
    ∑ a ∈ V, ∑ b ∈ V, φ a b * (h a - h b) =
      ∑ a ∈ V, h a * (∑ b ∈ V, φ a b - ∑ b ∈ V, φ b a) := by
  have e1 : ∑ a ∈ V, h a * (∑ b ∈ V, φ a b - ∑ b ∈ V, φ b a) =
      (∑ a ∈ V, ∑ b ∈ V, h a * φ a b) - ∑ a ∈ V, ∑ b ∈ V, h a * φ b a := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [mul_sub, Finset.mul_sum, Finset.mul_sum]
  have e2 : ∑ a ∈ V, ∑ b ∈ V, h a * φ b a = ∑ a ∈ V, ∑ b ∈ V, h b * φ a b := Finset.sum_comm
  rw [e1, e2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  ring

lemma sum_single_le {α : Type} (V : Finset α) (f : α → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (hf : ∀ a ∈ V, f a ≤ c) (huniq : ∀ a ∈ V, ∀ b ∈ V, f a ≠ 0 → f b ≠ 0 → a = b) :
    ∑ a ∈ V, f a ≤ c := by
  by_cases h : ∃ a ∈ V, f a ≠ 0
  · obtain ⟨a, ha, h0⟩ := h
    rw [Finset.sum_eq_single a (fun b hb ne => ?_) (fun c => (c ha).elim)]
    · exact hf a ha
    by_contra c'
    exact ne (huniq b hb a ha c' h0)
  · push Not at h
    rw [Finset.sum_eq_zero h]; exact hc

lemma sum_supp_le {α : Type} [DecidableEq α] (V S : Finset α) (f : α → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (hf : ∀ a ∈ V, f a ≤ c) (hs : ∀ a ∈ V, a ∉ S → f a ≤ 0) :
    ∑ a ∈ V, f a ≤ c * S.card := by
  rw [← Finset.sum_filter_add_sum_filter_not V (fun a => a ∈ S)]
  have h1 : ∑ a ∈ V.filter (fun a => a ∈ S), f a ≤ c * S.card := by
    refine le_trans (Finset.sum_le_card_nsmul _ _ c (fun a ha => hf a (Finset.mem_filter.1 ha).1)) ?_
    rw [nsmul_eq_mul, mul_comm]
    refine mul_le_mul_of_nonneg_left (Nat.cast_le.2 (Finset.card_le_card ?_)) hc
    exact fun a ha => (Finset.mem_filter.1 ha).2
  have h2 : ∑ a ∈ V.filter (fun a => a ∉ S), f a ≤ 0 :=
    Finset.sum_nonpos (fun a ha => hs a (Finset.mem_filter.1 ha).1 (Finset.mem_filter.1 ha).2)
  linarith

/-- Entry regions at truncated distance. -/
noncomputable def near (n : ℕ) (l𝓡 : List (List (Fin n))) (ent : ℕ → ℕ) (T : Tab) (L : ℕ) :
    Finset ℕ :=
  (Finset.range l𝓡.length).filter fun j => ent j = 1 ∧ T.dist (n + j) ≠ 0 ∧ T.dist (n + j) < L

lemma card_parts (W : Finset (Fin n)) (Q : Finset (Finset (Fin n)))
    (disj : ∀ R ∈ Q, ∀ R' ∈ Q, ∀ a ∈ R, a ∈ R' → R = R') (ne : ∀ R ∈ Q, R.Nonempty)
    (hW : ∀ w ∈ W, ∀ R ∈ Q, w ∉ R) : W.card + Q.card ≤ n := by
  have h1 : Q.card ≤ ∑ R ∈ Q, R.card := by
    rw [Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum (fun R hR => Finset.card_pos.2 (ne R hR))
  have h2 : (Q.biUnion id).card = ∑ R ∈ Q, R.card := by
    refine Finset.card_biUnion (fun R hR R' hR' ne' => ?_)
    rw [Function.onFun, Finset.disjoint_left]
    exact fun a h h' => ne' (disj R hR R' hR' a h h')
  have h3 : Disjoint W (Q.biUnion id) := by
    rw [Finset.disjoint_left]
    intro a ha hb
    obtain ⟨R, hR, haR⟩ := Finset.mem_biUnion.1 hb
    exact hW a ha R hR haR
  have h4 := Finset.card_le_univ (W ∪ Q.biUnion id)
  rw [Finset.card_union_of_disjoint h3, h2, Fintype.card_fin] at h4
  omega

/-- A region has only one node whose parent lies outside it. -/
lemma top_unique (hF : F.IsAcyclic) {M : Finset (Molecule n)} (hM : IsMolDecomp F M)
    {Q : Finset (Finset (Fin n))} (hQ : RegFacts F k M Q) {R : Finset (Fin n)} (hR : R ∈ Q)
    {c p c' p' : Fin n} (hc : c ∈ R) (hp : p ∉ R) (h : Par F M p c) (hc' : c' ∈ R)
    (hp' : p' ∉ R) (h' : Par F M p' c') : p = p' := by
  obtain ⟨μ, hμ, sub⟩ := hQ.mol R hR
  obtain ⟨m, hm, mmin⟩ := R.exists_min_image (fun v => F.dist v μ.root) (hQ.nonempty R hR)
  have key : ∀ c p : Fin n, c ∈ R → p ∉ R → Par F M p c → c = m := by
    intro c p hc hp h
    have rt : F.Reachable c μ.root := reach_root (hM.1 μ hμ) (sub hc)
    have e := h.2.2
    rw [rho_eq hM hμ (sub hc)] at e
    obtain ⟨q', _, _, hq'⟩ := exists_par_path h.1 (h.1.reachable.trans rt) e
    obtain ⟨W, hW⟩ := hQ.conn R hR c hc m hm
    obtain ⟨q, hq, hql⟩ := (reach_root (hM.1 μ hμ) (sub hm)).exists_path_of_dist
    have pin : p ∈ (W.append q).support := by
      refine path_sub_walk hF hq' p ?_
      rw [SimpleGraph.Walk.support_cons]
      exact List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support _)
    have pq : p ∈ q.support := by
      rcases (SimpleGraph.Walk.mem_support_append_iff _ _).1 pin with a | a
      · exact (hp (hW p a)).elim
      · exact a
    have h1 : F.dist p μ.root ≤ (q.dropUntil p pq).length := SimpleGraph.dist_le _
    have h2 := congrArg SimpleGraph.Walk.length (q.take_spec pq)
    rw [SimpleGraph.Walk.length_append] at h2
    have h3 : (q.takeUntil p pq).length ≠ 0 := fun z => by
      have : m = p := SimpleGraph.Walk.eq_of_length_eq_zero z
      exact hp (this ▸ hm)
    have h4 : F.dist m μ.root ≤ F.dist c μ.root := mmin c hc
    have dc : F.dist c μ.root = F.dist m μ.root := by omega
    refine top_le hF hM hQ hR hc hm hp h ?_
    rw [rho_eq hM hμ (sub hm)]
    exact dc
  have a := key c p hc hp h
  have b := key c' p' hc' hp' h'
  rw [a] at h
  rw [b] at h'
  exact par_uniq hF hM h h'

include s in
lemma count (φ : EncVtx n → EncVtx n → ℝ)
    (hφ : IsEncFlow G F k θ lM.toFinset (l𝓡.map List.toFinset).toFinset φ) (L : ℕ) :
    (L : ℝ) * encFlowValue F k lM.toFinset (l𝓡.map List.toFinset).toFinset φ ≤
      L * ((near n l𝓡 ent T L).card : ℝ) + 4 * n := by
  set M := lM.toFinset with hM
  set Q := (l𝓡.map List.toFinset).toFinset with hQ
  set V := encVerts F k M Q with hV
  have cap : ∀ a b, φ a b ≤ (encCap G F k θ M Q a b : ℝ) := fun a b => (hφ.1 a b).2
  have pos : ∀ a b, 0 ≤ φ a b := fun a b => (hφ.1 a b).1
  have zero : ∀ a b, encCap G F k θ M Q a b = 0 → φ a b = 0 := by
    intro a b e
    have := cap a b
    rw [e, Nat.cast_zero] at this
    exact le_antisymm this (pos a b)
  have nz : ∀ a b, φ a b ≠ 0 → 0 < encCap G F k θ M Q a b := fun a b h =>
    Nat.pos_of_ne_zero (fun c => h (zero a b c))
  have into_s : ∀ a, φ a .s = 0 := fun a => zero _ _ (by cases a <;> simp [encCap])
  have out_t : ∀ b, φ .t b = 0 := fun b => zero _ _ (by cases b <;> simp [encCap])
  have sV : EncVtx.s ∈ V := by simp [hV, encVerts]
  have tV : EncVtx.t ∈ V := by simp [hV, encVerts]
  have st : (EncVtx.s : EncVtx n) ≠ .t := by simp
  set out : EncVtx n → ℝ := fun a => ∑ b ∈ V, φ a b with hout
  set inn : EncVtx n → ℝ := fun a => ∑ b ∈ V, φ b a with hinn
  set val := encFlowValue F k M Q φ with hval
  have cons : ∀ v ∈ V, v ≠ .s → v ≠ .t → inn v = out v := fun v hv h1 h2 => hφ.2 v hv h1 h2
  have vals : val = out .s := by
    rw [hval]
    unfold encFlowValue
    rw [← hV, Finset.sum_eq_zero (fun a _ => into_s a), sub_zero]
  have outt : out .t = 0 := Finset.sum_eq_zero (fun b _ => out_t b)
  have inns : inn .s = 0 := Finset.sum_eq_zero (fun b _ => into_s b)
  -- value arrives at the sink
  have innt : inn .t = val := by
    have total : ∑ a ∈ V, out a = ∑ a ∈ V, inn a := Finset.sum_comm
    have : ∑ a ∈ V, (out a - inn a) = (out .s - inn .s) + (out .t - inn .t) := by
      refine Finset.sum_eq_add _ _ st (fun c hc ne => ?_) (fun c => (c sV).elim)
        (fun c => (c tV).elim)
      rw [cons c hc ne.1 ne.2, sub_self]
    rw [Finset.sum_sub_distrib, total, sub_self, inns, outt, ← vals] at this
    linarith
  -- potential
  set h : EncVtx n → ℝ := fun a => (pot l𝓡 T L a : ℝ) with hh
  have ident : (L : ℝ) * val = ∑ a ∈ V, ∑ b ∈ V, φ a b * (h a - h b) := by
    rw [flow_identity]
    have : ∑ a ∈ V, h a * (out a - inn a) = h .s * (out .s - inn .s) := by
      refine Finset.sum_eq_single _ (fun a ha ne => ?_) (fun c => (c sV).elim)
      by_cases ht : a = .t
      · have : h a = 0 := by rw [ht, hh]; simp [pot]
        rw [this, zero_mul]
      · rw [cons a ha ne ht, sub_self, mul_zero]
    rw [this, inns, sub_zero, ← vals, hh]
    simp [pot]
  rw [ident, ← Finset.sum_erase_add _ _ sV]
  -- arcs out of the source
  have first : ∑ b ∈ V, φ .s b * (h .s - h b) ≤ (L : ℝ) * ((near n l𝓡 ent T L).card : ℝ) := by
    have := sum_supp_le V ((near n l𝓡 ent T L).image fun j => EncVtx.minusRegion (Rg l𝓡 j))
      (fun b => φ .s b * (h .s - h b)) L (Nat.cast_nonneg _) (fun b _ => ?_) (fun b _ nm => ?_)
    · refine le_trans this (mul_le_mul_of_nonneg_left (Nat.cast_le.2 Finset.card_image_le)
        (Nat.cast_nonneg _))
    · have h1 : φ .s b ≤ 1 := by
        refine le_trans (cap _ _) ?_
        have : encCap G F k θ M Q .s b ≤ 1 := by
          cases b <;> simp only [encCap] <;> (try split) <;> omega
        exact_mod_cast this
      have h2 : h .s = L := by simp [hh, pot]
      have h3 : 0 ≤ h b := Nat.cast_nonneg _
      rw [h2]
      have h4 := pos .s b
      have h5 : (0 : ℝ) ≤ L := Nat.cast_nonneg _
      nlinarith [mul_nonneg h4 h3, mul_nonneg (sub_nonneg.2 h1) h5]
    · by_cases e : φ .s b = 0
      · simp [e]
      have c := nz _ _ e
      cases b with
      | minusRegion R =>
        simp only [encCap] at c
        split at c
        case isFalse => omega
        case isTrue hc =>
          obtain ⟨hR, r, rM, rR⟩ := hc
          obtain ⟨j, hj, rfl⟩ := mem_fam.1 hR
          have ej : ent j = 1 := by
            refine (s.out.ent j (by rwa [rg_len])).2 ⟨by rwa [rg_len], molT (.special r), ?_, ?_, ?_⟩
            · exact List.mem_map_of_mem (f := molT) (List.mem_toFinset.1 rM)
            · exact one_ne_zero
            · exact (mem_rg hj r).2 rR
          have : ¬ (T.dist (n + j) ≠ 0 ∧ T.dist (n + j) < L) := fun c' =>
            nm (Finset.mem_image.2 ⟨j, Finset.mem_filter.2 ⟨Finset.mem_range.2 hj, ej, c'⟩, rfl⟩)
          have hb : pot l𝓡 T L (.minusRegion (Rg l𝓡 j)) = L := by
            show dd L (T.dist (n + idx l𝓡 (Rg l𝓡 j))) = L
            rw [idx_eq s hj]
            unfold dd
            split <;> omega
          have : h .s - h (.minusRegion (Rg l𝓡 j)) = 0 := by
            simp only [hh, hb]
            simp [pot]
          rw [this, mul_zero]
      | s => simp [encCap] at c
      | t => simp [encCap] at c
      | minusNode _ => simp [encCap] at c
      | plusNode _ => simp [encCap] at c
      | plusRegion _ => simp [encCap] at c
  -- the other arcs
  have rest : ∑ a ∈ V.erase .s, ∑ b ∈ V, φ a b * (h a - h b) ≤ ∑ a ∈ V.erase .s, out a := by
    refine Finset.sum_le_sum (fun a ha => Finset.sum_le_sum (fun b _ => ?_))
    by_cases e : φ a b = 0
    · simp [e]
    have := arc_pot s L a b (nz _ _ e) (Finset.mem_erase.1 ha).1
    have : h a ≤ h b + 1 := by
      simp only [hh]; exact_mod_cast this
    have h4 := pos a b
    nlinarith [mul_le_mul_of_nonneg_left (show h a - h b ≤ 1 by linarith) h4]
  -- split the vertices
  set VN := (Finset.univ.filter fun u : Fin n =>
    InL F M Q u ∨ Internal F M u).image EncVtx.minusNode with hVN
  set VR := Q.image (EncVtx.minusRegion (n := n)) with hVR
  set VP := (Finset.univ.filter fun u : Fin n => Slack k F u).image EncVtx.plusNode ∪
    Q.image EncVtx.plusRegion with hVP
  have Veq : V.erase .s = {EncVtx.t} ∪ (VN ∪ VR ∪ VP) := by
    ext x
    rw [Finset.mem_erase, hV]
    cases x <;> simp [encVerts, hVN, hVR, hVP]
  have d1 : Disjoint ({EncVtx.t} : Finset (EncVtx n)) (VN ∪ VR ∪ VP) := by
    rw [Finset.disjoint_singleton_left]
    simp [hVN, hVR, hVP]
  have d2 : Disjoint (VN ∪ VR) VP := by
    rw [Finset.disjoint_left]
    intro x hx hy
    cases x <;> simp [hVN, hVR, hVP] at hx hy
  have d3 : Disjoint VN VR := by
    rw [Finset.disjoint_left]
    intro x hx hy
    cases x <;> simp [hVN, hVR] at hx hy
  have split : ∑ a ∈ V.erase .s, out a = ∑ a ∈ VN, out a + ∑ a ∈ VR, out a + ∑ a ∈ VP, out a := by
    rw [Veq, Finset.sum_union d1, Finset.sum_singleton, outt, zero_add, Finset.sum_union d2,
      Finset.sum_union d3]
  have subV : VN ⊆ V ∧ VR ⊆ V ∧ VP ⊆ V := by
    have : ∀ x ∈ VN ∪ VR ∪ VP, x ∈ V := by
      intro x hx
      have : x ∈ V.erase .s := by rw [Veq]; exact Finset.mem_union_right _ hx
      exact Finset.mem_of_mem_erase this
    exact ⟨fun x hx => this x (by simp [hx]), fun x hx => this x (by simp [hx]),
      fun x hx => this x (by simp [hx])⟩
  have sumP : ∑ a ∈ VP, out a ≤ val := by
    rw [← innt]
    have : ∀ a ∈ VP, out a = φ a .t := by
      intro a ha
      refine Finset.sum_eq_single _ (fun b _ ne => ?_) (fun c => (c tV).elim)
      refine zero _ _ ?_
      have : (∃ u, a = .plusNode u) ∨ (∃ u, a = .plusRegion u) := by
        rw [hVP, Finset.mem_union, Finset.mem_image, Finset.mem_image] at ha
        rcases ha with ⟨u, _, e⟩ | ⟨u, _, e⟩
        exacts [Or.inl ⟨u, e.symm⟩, Or.inr ⟨u, e.symm⟩]
      rcases this with ⟨u, e⟩ | ⟨u, e⟩ <;> subst e <;> cases b <;>
        first | exact (ne rfl).elim | simp [encCap]
    rw [Finset.sum_congr rfl this]
    exact Finset.sum_le_sum_of_subset_of_nonneg subV.2.2 (fun b _ _ => pos b .t)
  -- descending arcs
  set D := ∑ a ∈ VN, out a with hD
  have regionin : ∀ a ∈ VR, out a = φ .s a + ∑ x ∈ VN, φ x a := by
    intro a ha
    obtain ⟨R, hR, rfl⟩ := Finset.mem_image.1 ha
    rw [← cons _ (subV.2.1 ha) (by simp) (by simp)]
    have : ∑ x ∈ insert EncVtx.s VN, φ x (.minusRegion R) = inn (.minusRegion R) := by
      refine Finset.sum_subset (Finset.insert_subset sV subV.1) (fun x hx nm => ?_)
      refine zero _ _ ?_
      cases x with
      | s => exact (nm (Finset.mem_insert_self _ _)).elim
      | minusNode u =>
        simp only [encCap]
        refine if_neg (fun c => nm (Finset.mem_insert_of_mem ?_))
        rw [hVN]
        exact Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, Or.inl c.1⟩)
      | _ => simp [encCap]
    rw [← this, Finset.sum_insert]
    intro c
    simp [hVN] at c
  have sumR : ∑ a ∈ VR, out a ≤ val + D := by
    rw [Finset.sum_congr rfl regionin, Finset.sum_add_distrib]
    refine add_le_add ?_ ?_
    · rw [vals]
      exact Finset.sum_le_sum_of_subset_of_nonneg subV.2.1 (fun b _ _ => pos .s b)
    · rw [Finset.sum_comm, hD]
      exact Finset.sum_le_sum (fun x _ =>
        Finset.sum_le_sum_of_subset_of_nonneg subV.2.1 (fun b _ _ => pos x b))
  -- the heads of descending arcs
  have rf' := rf s
  have capone : ∀ x b, (x = .s ∨ x ∈ VN) → φ x b ≤ 1 := by
    intro x b hx
    refine le_trans (cap _ _) ?_
    have : encCap G F k θ M Q x b ≤ 1 := by
      rcases hx with rfl | hx
      · cases b <;> simp only [encCap] <;> (try split) <;> omega
      · obtain ⟨u, _, rfl⟩ := Finset.mem_image.1 hx
        cases b <;> simp only [encCap] <;> (try split) <;> omega
    exact_mod_cast this
  have Qc : Q.card ≤ n := by
    have := card_parts ∅ Q rf'.disj rf'.nonempty (by simp)
    omega
  have valle : val ≤ n := by
    have := sum_supp_le V VR (fun b => φ .s b) 1 zero_le_one (fun b _ => capone _ _ (Or.inl rfl))
      (fun b _ nm => ?_)
    · rw [vals]
      refine le_trans this ?_
      rw [one_mul]
      exact Nat.cast_le.2 (le_trans Finset.card_image_le Qc)
    · refine le_of_eq (zero _ _ ?_)
      cases b with
      | minusRegion R =>
        simp only [encCap]
        exact if_neg (fun c => nm (Finset.mem_image_of_mem _ c.1))
      | _ => simp [encCap]
  have Dle : D ≤ n := by
    set W := Finset.univ.filter fun v : Fin n => ¬ RCovered Q v with hW
    have Sc : (W.image EncVtx.minusNode ∪ VR).card ≤ n := by
      have h1 := card_parts W Q rf'.disj rf'.nonempty (fun w hw R hR c =>
        (Finset.mem_filter.1 hw).2 ⟨R, hR, c⟩)
      refine le_trans (Finset.card_union_le _ _) (le_trans (add_le_add Finset.card_image_le
        Finset.card_image_le) h1)
    have arcs : ∀ X b, φ (.minusNode X) b ≠ 0 →
        (∃ c, b = .minusNode c ∧ ¬ RCovered Q c ∧ Par F M X c) ∨
        (∃ R c, b = .minusRegion R ∧ R ∈ Q ∧ c ∈ R ∧ X ∉ R ∧ Par F M X c) := by
      intro X b e
      have c := nz _ _ e
      cases b with
      | minusNode c' =>
        simp only [encCap] at c
        split at c
        case isFalse => omega
        case isTrue hc =>
          exact Or.inl ⟨c', rfl, hc.2.1, (child_iff s X c').1 hc.2.2⟩
      | minusRegion R =>
        simp only [encCap] at c
        split at c
        case isFalse => omega
        case isTrue hc =>
          obtain ⟨inl, hR, c', cR, ch⟩ := hc
          refine Or.inr ⟨R, c', rfl, hR, cR, fun h => ?_, (child_iff s X c').1 ch⟩
          exact (rcov_iff s X).1 ⟨R, hR, h⟩ (inL_not_reg s inl)
      | s => simp [encCap] at c
      | t => simp [encCap] at c
      | plusNode _ => simp [encCap] at c
      | plusRegion _ => simp [encCap] at c
    rw [hD, hout, Finset.sum_comm]
    have := sum_supp_le V (W.image EncVtx.minusNode ∪ VR) (fun b => ∑ x ∈ VN, φ x b) 1
      zero_le_one (fun b _ => ?_) (fun b _ nm => ?_)
    · refine le_trans this ?_
      rw [one_mul]
      exact Nat.cast_le.2 Sc
    · refine sum_single_le VN (fun x => φ x b) 1 zero_le_one (fun x hx => capone _ _ (Or.inr hx))
        (fun x hx y hy ex ey => ?_)
      obtain ⟨X, _, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨Y, _, rfl⟩ := Finset.mem_image.1 hy
      congr 1
      rcases arcs X b ex with ⟨c, e1, _, p1⟩ | ⟨R, c, e1, hR, cR, XR, p1⟩
      · rcases arcs Y b ey with ⟨c', e2, _, p2⟩ | ⟨R', c', e2, _⟩
        · rw [e1] at e2
          cases e2
          exact par_uniq s.forest.2 s.mol p1 p2
        · rw [e1] at e2; cases e2
      · rcases arcs Y b ey with ⟨c', e2, _⟩ | ⟨R', c', e2, _, cR', YR, p2⟩
        · rw [e1] at e2; cases e2
        · rw [e1] at e2
          cases e2
          exact top_unique s.forest.2 s.mol rf' hR cR XR p1 cR' YR p2
    · refine Finset.sum_nonpos (fun x hx => ?_)
      obtain ⟨X, _, rfl⟩ := Finset.mem_image.1 hx
      by_contra c
      have e : φ (.minusNode X) b ≠ 0 := fun h => c h.le
      apply nm
      rcases arcs X b e with ⟨c', e1, nr, _⟩ | ⟨R, c', e1, hR, _⟩
      · rw [e1]
        exact Finset.mem_union_left _ (Finset.mem_image_of_mem _
          (Finset.mem_filter.2 ⟨Finset.mem_univ _, nr⟩))
      · rw [e1]
        exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hR)
  rw [split] at rest
  linarith

end MinDegST.AddOne.L161
end

section
set_option autoImplicit false

open Classical

namespace MinDegST.AddOne.L161

open MinDegST.Enc MinDegST.AddOne.Dev.L169

variable {n : ℕ} {G F : SimpleGraph (Fin n)} {k θ : ℕ} {es fs : List (Fin n × Fin n)}
  {lM : List (Molecule n)} {l𝓡 : List (List (Fin n))} {reg pc ent : ℕ → ℕ} {po : List ℕ}
  {T : Tab} {ord : List ℕ}

lemma nodup_le {l : List ℕ} {m : ℕ} (h : l.Nodup) (hlt : ∀ v ∈ l, v < m) : l.length ≤ m := by
  rw [← List.toFinset_card_of_nodup h]
  have : l.toFinset ⊆ Finset.range m := fun v hv =>
    Finset.mem_range.2 (hlt v (List.mem_toFinset.1 hv))
  simpa using Finset.card_le_card this

lemma sel_sub (B : ℕ) (dist : ℕ → ℕ) : ∀ (l : List ℕ) (tot : ℕ),
    (sel B dist tot l).Sublist l := by
  intro l
  induction l with
  | nil => intro tot; simp [sel]
  | cons a t ih =>
    intro tot
    rw [sel]
    split_ifs
    · exact (ih _).cons_cons _
    · exact (ih _).cons _

lemma sel_ge (B : ℕ) (dist : ℕ → ℕ) : ∀ (l : List ℕ) (tot K : ℕ), K ≤ l.length →
    tot + ((l.take K).map dist).sum ≤ B → K ≤ (sel B dist tot l).length := by
  intro l
  induction l with
  | nil =>
    intro tot K h _
    have : K = 0 := by simpa using h
    omega
  | cons a t ih =>
    intro tot K h hs
    cases K with
    | zero => exact Nat.zero_le _
    | succ K =>
      rw [List.take_succ_cons, List.map_cons, List.sum_cons] at hs
      rw [sel, if_pos (by omega), List.length_cons]
      exact Nat.succ_le_succ (ih (tot + dist a) K (by simpa using h) (by omega))

lemma sorted_take (dist : ℕ → ℕ) (L : ℕ) : ∀ (l : List ℕ),
    l.Pairwise (fun a b => dist a ≤ dist b) → ∀ K,
    K ≤ (l.filter fun x => dist x < L).length → ∀ x ∈ l.take K, dist x < L := by
  intro l
  induction l with
  | nil => intro _ K _ x hx; simp at hx
  | cons a t ih =>
    intro hp K hK x hx
    rw [List.pairwise_cons] at hp
    cases K with
    | zero => simp at hx
    | succ K =>
      by_cases ha : dist a < L
      · rw [List.filter_cons_of_pos (by simpa using ha), List.length_cons] at hK
        rw [List.take_succ_cons] at hx
        rcases List.mem_cons.1 hx with rfl | hx
        · exact ha
        · exact ih hp.2 K (by omega) x hx
      · have : (a :: t).filter (fun x => dist x < L) = [] := by
          rw [List.filter_eq_nil_iff]
          intro y hy
          rcases List.mem_cons.1 hy with rfl | hy
          · simpa using ha
          · have := hp.1 y hy
            simp only [decide_eq_true_eq]
            omega
        rw [this] at hK
        simp at hK

variable (s : Setting G F k es fs lM l𝓡 reg pc ent po T ord)

include s in
lemma q_le (hn : 1 ≤ n) (φ : EncVtx n → EncVtx n → ℝ)
    (hφ : IsEncFlow G F k θ lM.toFinset (l𝓡.map List.toFinset).toFinset φ) (Q : ℝ) (hQ : 0 < Q)
    (hv : Q ≤ encFlowValue F k lM.toFinset (l𝓡.map List.toFinset).toFinset φ) :
    ⌈Q / 2⌉₊ ≤ (sel (12 * n) T.dist 0 (entries n ent ord)).length := by
  have cert := s.out.cert
  have Dn : (dataOf k es fs lM l𝓡).n = n := rfl
  set L := ⌊8 * (n : ℝ) / Q⌋₊ + 1 with hL
  have nr : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have c := count s φ hφ L
  set N := (near n l𝓡 ent T L).card with hN
  have Lq : 8 * (n : ℝ) < L * Q := by
    have : 8 * (n : ℝ) / Q < L := by
      rw [hL]; push_cast; exact Nat.lt_floor_add_one _
    rwa [div_lt_iff₀ hQ] at this
  have Lpos : (0 : ℝ) < L := by
    rw [hL]; positivity
  have NQ : Q / 2 ≤ N := by
    have h1 : (L : ℝ) * Q ≤ L * N + 4 * n :=
      le_trans (mul_le_mul_of_nonneg_left hv Lpos.le) c
    have h2 : (L : ℝ) * (Q / 2) ≤ L * N := by
      have : (L : ℝ) * (Q / 2) = L * Q / 2 := by ring
      rw [this]; linarith
    exact le_of_mul_le_mul_left h2 Lpos
  set E := entries n ent ord with hE
  have Esub : E.Sublist ord := by rw [hE]; exact List.filter_sublist
  have Esort : E.Pairwise (fun a b => T.dist a ≤ T.dist b) := cert.sorted.sublist Esub
  have Nfil : N ≤ (E.filter fun x => T.dist x < L).length := by
    have : (near n l𝓡 ent T L).image (fun j => n + j) ⊆
        (E.filter fun x => T.dist x < L).toFinset := by
      intro o ho
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 ho
      obtain ⟨hr, ej, d0, dl⟩ := Finset.mem_filter.1 hj
      rw [Finset.mem_range] at hr
      rw [List.mem_toFinset, List.mem_filter]
      refine ⟨?_, by simpa using dl⟩
      rw [hE]
      unfold entries
      rw [List.mem_filter]
      refine ⟨(cert.mem (n + j) (by rw [Dn, rg_len]; omega)).2 d0, ?_⟩
      rw [decide_eq_true_eq, Nat.add_sub_cancel_left]
      exact ⟨by omega, ej⟩
    have := le_trans (Finset.card_le_card this) (List.toFinset_card_le _)
    rwa [Finset.card_image_of_injective _ (fun a b h => Nat.add_left_cancel h)] at this
  set K := ⌈Q / 2⌉₊ with hK
  have KN : K ≤ N := Nat.ceil_le.2 NQ
  have KE : K ≤ E.length := le_trans KN (le_trans Nfil (List.length_filter_le _ _))
  refine sel_ge _ _ _ _ _ KE ?_
  rw [Nat.zero_add]
  have near' : ∀ x ∈ E.take K, T.dist x < L :=
    sorted_take T.dist L E Esort K (le_trans KN Nfil)
  have len : ((E.take K).map T.dist).length = K := by
    rw [List.length_map, List.length_take, Nat.min_eq_left KE]
  by_cases h1 : 1 ≤ Q
  · have : ((E.take K).map T.dist).sum ≤ K * ⌊8 * (n : ℝ) / Q⌋₊ := by
      have := List.sum_le_card_nsmul ((E.take K).map T.dist) ⌊8 * (n : ℝ) / Q⌋₊ (by
        intro x hx
        obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hx
        have := near' o ho
        omega)
      rwa [len, smul_eq_mul] at this
    refine le_trans this ?_
    have a : (K : ℝ) ≤ Q / 2 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have b : (⌊8 * (n : ℝ) / Q⌋₊ : ℝ) ≤ 8 * n / Q := Nat.floor_le (by positivity)
    have : (K : ℝ) * (⌊8 * (n : ℝ) / Q⌋₊ : ℝ) ≤ 12 * n := by
      refine le_trans (mul_le_mul a b (Nat.cast_nonneg _) (by positivity)) ?_
      have e : (Q / 2 + 1) * (8 * (n : ℝ) / Q) = 4 * n + 8 * n / Q := by
        field_simp
        ring
      rw [e]
      have : 8 * (n : ℝ) / Q ≤ 8 * n := div_le_self (by positivity) h1
      linarith
    exact_mod_cast this
  · have K1 : K ≤ 1 := Nat.ceil_le.2 (by push_cast; linarith [not_le.1 h1])
    have ob : ∀ x ∈ E.take K, T.dist x ≤ 2 * n + 1 := by
      intro x hx
      have xo : x ∈ ord := Esub.subset (List.take_subset _ _ hx)
      have d := cert.dle x xo
      have ol := nodup_le cert.nodup cert.lt
      rw [Dn, rg_len] at ol
      have : l𝓡.length ≤ n := by
        have h := (card_parts ∅ (l𝓡.map List.toFinset).toFinset (rf s).disj (rf s).nonempty
          (by simp))
        rw [List.toFinset_card_of_nodup s.rfam, List.length_map] at h
        omega
      omega
    have := List.sum_le_card_nsmul ((E.take K).map T.dist) (2 * n + 1) (by
      intro x hx
      obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hx
      exact ob o ho)
    rw [len, smul_eq_mul] at this
    refine le_trans this (le_trans (Nat.mul_le_mul_right _ K1) ?_)
    omega

include s in
lemma half_flow_augmenting_chains (hθ : 1 ≤ θ) (hn : 1 ≤ n) (φ : EncVtx n → EncVtx n → ℝ)
    (hφ : IsEncFlow G F k θ lM.toFinset (l𝓡.map List.toFinset).toFinset φ) (Q : ℝ) (hQ : 0 < Q)
    (hv : Q ≤ encFlowValue F k lM.toFinset (l𝓡.map List.toFinset).toFinset φ) :
    ∃ lA : List (Chain n),
      encChains lA = (chainsOut (dataOf k es fs lM l𝓡) reg ent T ord).map (fun x : ℕ => (x : ℤ)) ∧
      lA.Nodup ∧
      (∀ A ∈ lA, IsAugmentingChain G F k lM.toFinset (l𝓡.map List.toFinset).toFinset A) ∧
      Q / 2 ≤ (lA.length : ℝ) := by
  have cert := s.out.cert
  have Dn : (dataOf k es fs lM l𝓡).n = n := rfl
  set S := sel (12 * n) T.dist 0 (entries n ent ord) with hS
  have Sent : S.Sublist (entries n ent ord) := sel_sub _ _ _ _
  have Sord : S.Sublist ord := Sent.trans List.filter_sublist
  have Snd : S.Nodup := cert.nodup.sublist Sord
  have info : ∀ o ∈ S, ∃ j, o = n + j ∧ j < l𝓡.length ∧ ent j = 1 ∧ n + j ∈ ord := by
    intro o ho
    have h := Sent.subset ho
    unfold entries at h
    rw [List.mem_filter, decide_eq_true_eq] at h
    obtain ⟨mem, ge, e⟩ := h
    have lt := cert.lt o mem
    rw [Dn, rg_len] at lt
    exact ⟨o - n, by omega, by omega, e, by rwa [Nat.add_sub_cancel' ge]⟩
  have ex : ∀ o, ∃ A : Chain n, o ∈ S →
      IsAugmentingChain G F k lM.toFinset (l𝓡.map List.toFinset).toFinset A ∧
      encChain A = (chainCode (chainOf (dataOf k es fs lM l𝓡) reg T o)).map
        (fun x : ℕ => (x : ℤ)) ∧
      ∃ w ∈ Rg l𝓡 (o - n), A.ws.head? = some w := by
    intro o
    by_cases ho : o ∈ S
    · obtain ⟨j, rfl, hj, e, mem⟩ := info o ho
      obtain ⟨A, a, b, c⟩ := chain_exists s hθ hj e mem
      exact ⟨A, fun _ => ⟨a, b, by rwa [Nat.add_sub_cancel_left]⟩⟩
    · exact ⟨⟨[], []⟩, fun h => (ho h).elim⟩
  choose A hA using ex
  refine ⟨S.map A, ?_, ?_, ?_, ?_⟩
  · have e : chainsOut (dataOf k es fs lM l𝓡) reg ent T ord =
        S.length :: S.flatMap (fun o => chainCode (chainOf (dataOf k es fs lM l𝓡) reg T o)) := by
      rw [hS]
      rfl
    rw [e, List.map_cons, List.map_flatMap]
    unfold encChains
    rw [List.length_map, List.flatMap_map]
    congr 1
    exact List.flatMap_congr (fun o ho => (hA o ho).2.1)
  · refine (List.nodup_map_iff_inj_on Snd).2 (fun a ha b hb e => ?_)
    obtain ⟨wa, ma, ha'⟩ := (hA a ha).2.2
    obtain ⟨wb, mb, hb'⟩ := (hA b hb).2.2
    rw [e, hb'] at ha'
    cases ha'
    obtain ⟨i, rfl, hi, _⟩ := info a ha
    obtain ⟨j, rfl, hj, _⟩ := info b hb
    rw [Nat.add_sub_cancel_left] at ma mb
    rw [Rg_disj s hi hj ma mb]
  · intro B hB
    obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hB
    exact (hA o ho).1
  · rw [List.length_map]
    refine le_trans (Nat.le_ceil _) (Nat.cast_le.2 ?_)
    exact q_le s hn φ hφ Q hQ hv

end MinDegST.AddOne.L161
end

section
set_option autoImplicit false
set_option maxHeartbeats 2000000

open Classical

namespace MinDegST.AddOne.L161

open MinDegST.Enc MinDegST.AddOne.Dev.L169

variable {n : ℕ}

abbrev ZZ (l : List ℕ) : List ℤ := l.map fun x : ℕ => (x : ℤ)

lemma mols_enc' (lM : List (Molecule n)) :
    encMolecules lM = ZZ ((lM.map molT).length :: triples (lM.map molT)) := by
  have : lM.flatMap encMolecule = ZZ (triples (lM.map molT)) := by
    induction lM with
    | nil => rfl
    | cons a t ih =>
      simp only [triples, ZZ, List.flatMap_cons, List.map_cons, List.map_append] at ih ⊢
      rw [ih]
      cases a <;> rfl
  simp [encMolecules, ZZ, this]

lemma triples_inj : ∀ a b : List (ℕ × ℕ × ℕ), triples a = triples b → a = b := by
  intro a
  induction a with
  | nil =>
    intro b h
    cases b with
    | nil => rfl
    | cons y t => simp [triples] at h
  | cons x s ih =>
    intro b h
    cases b with
    | nil => simp [triples] at h
    | cons y t =>
      obtain ⟨x1, x2, x3⟩ := x
      obtain ⟨y1, y2, y3⟩ := y
      simp only [triples, List.flatMap_cons, List.cons_append, List.nil_append, List.cons.injEq] at h
      obtain ⟨h1, h2, h3, h4⟩ := h
      rw [h1, h2, h3, ih t h4]

end MinDegST.AddOne.L161

namespace MinDegST.Chains

open MinDegST.AddOne MinDegST.Enc MinDegST.AddOne.L161

theorem _root_.MinDegST.Chains.chk_half_flow_augmenting_chains {n : ℕ} {G F : SimpleGraph (Fin n)} {k θ : ℕ} {es fs : List (Fin n × Fin n)}
    {lM : List (Molecule n)} {l𝓡 : List (List (Fin n))} {reg pc ent : ℕ → ℕ} {po : List ℕ}
    {T : Tab} {ord : List ℕ} {ms : List (ℕ × ℕ × ℕ)}
    (conn : G.Connected) (els : IsEdgeListOf G es) (tree : HasSpanningTreeLE G k)
    (forest : IsForestOf G F) (feas : Feasible k F) (fls : IsEdgeListOf F fs)
    (mnd : lM.Nodup) (mol : IsMolDecomp F lM.toFinset) (rnd : ∀ S ∈ l𝓡, S.Nodup)
    (rfam : (l𝓡.map List.toFinset).Nodup)
    (regs : IsRegionsOf G F k lM.toFinset (l𝓡.map List.toFinset).toFinset)
    (hms : encMolecules lM = (ms.length :: triples ms).map (fun x : ℕ => (x : ℤ)))
    (out : COut ⟨n, k, es.map (fun e => (e.1.val, e.2.val)), fs.map (fun e => (e.1.val, e.2.val)),
      ms, l𝓡.map (fun S => S.map Fin.val)⟩ reg pc ent po T ord)
    (hθ : 1 ≤ θ) (hn : 1 ≤ n) (φ : EncVtx n → EncVtx n → ℝ)
    (hφ : IsEncFlow G F k θ lM.toFinset (l𝓡.map List.toFinset).toFinset φ) (Q : ℝ) (hQ : 0 < Q)
    (hv : Q ≤ encFlowValue F k lM.toFinset (l𝓡.map List.toFinset).toFinset φ) :
    ∃ lA : List (Chain n),
      encChains lA = (chainsOut ⟨n, k, es.map (fun e => (e.1.val, e.2.val)),
          fs.map (fun e => (e.1.val, e.2.val)), ms, l𝓡.map (fun S => S.map Fin.val)⟩
          reg ent T ord).map (fun x : ℕ => (x : ℤ)) ∧
      lA.Nodup ∧
      (∀ A ∈ lA, IsAugmentingChain G F k lM.toFinset (l𝓡.map List.toFinset).toFinset A) ∧
      Q / 2 ≤ (lA.length : ℝ) := by
  have e : ms = lM.map molT := by
    have h := (mols_enc' lM).symm.trans hms
    have h' := List.map_injective_iff.2 Nat.cast_injective h
    exact (triples_inj _ _ (List.cons.inj h').2).symm
  subst e
  have s : Setting G F k es fs lM l𝓡 reg pc ent po T ord :=
    ⟨conn, els, tree, forest, feas, fls, mnd, mol, rnd, rfam, regs, out⟩
  exact MinDegST.AddOne.L161.half_flow_augmenting_chains s hθ hn φ hφ Q hQ hv

end MinDegST.Chains
end

theorem solution : type_of% @MinDegST.Chains.chk_half_flow_augmenting_chains := @MinDegST.Chains.chk_half_flow_augmenting_chains
