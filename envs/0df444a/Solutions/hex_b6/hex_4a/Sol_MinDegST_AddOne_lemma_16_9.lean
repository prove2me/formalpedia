-- Prove2me | solution 1 for MinDegST.AddOne.lemma_16_9
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T10:35:47.208321+00:00
-- url     : https://prove2.me/submissions/eff74ae9-8843-4634-8720-8e36c4fb99cf

import Mathlib
import Definitions.hex_0f.hex_30.Def_MinDegST_AddOne_Graph
import Definitions.hex_14.hex_aa.Def_MinDegST_AddOne_Molecules
import Definitions.hex_e6.hex_ab.Def_MinDegST_AddOne_PathEncoding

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

/-- Parent structure of a spanning tree rooted at a leaf, and exit edges of the regions. -/
lemma tree_exits (T : SimpleGraph (Fin n)) (hT : T.IsTree) (k : ℕ) (hk : 2 ≤ k)
    (hdeg : ∀ v, deg T v ≤ k) (hn : 2 ≤ n) (Q : Finset (Finset (Fin n)))
    (hne : ∀ R ∈ Q, R.Nonempty) (hdisj : ∀ R ∈ Q, ∀ R' ∈ Q, ∀ a ∈ R, a ∈ R' → R = R')
    (hQ : Q.Nonempty) :
    ∃ Rbad ∈ Q, ∃ (r : Fin n) (x y : Finset (Fin n) → Fin n),
      (∀ R ∈ Q, R ≠ Rbad → x R ∈ R ∧ y R ∉ R ∧ T.Adj (x R) (y R) ∧
        T.dist r (y R) + 1 = T.dist r (x R)) ∧
      (∀ (u : Fin n) (S : Finset (Fin n)), (∀ v ∈ S, T.Adj u v ∧ T.dist r v = T.dist r u + 1) →
        S.card ≤ k - 1) := by
  classical
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 hn
  obtain ⟨r, hr⟩ := hT.exists_vert_degree_one_of_nontrivial
  have hr1 : deg T r = 1 := by
    rw [← hr, ← SimpleGraph.card_neighborFinset_eq_degree]
    unfold deg
    congr 1
    ext w
    simp
  have hrb : ∃ Rbad ∈ Q, ∀ R ∈ Q, R ≠ Rbad → r ∉ R := by
    by_cases h : ∃ R ∈ Q, r ∈ R
    · obtain ⟨R0, h0, hr0⟩ := h
      exact ⟨R0, h0, fun R hR hne' hrR => hne' (hdisj R hR R0 h0 r hrR hr0)⟩
    · obtain ⟨R0, h0⟩ := hQ
      exact ⟨R0, h0, fun R hR _ hrR => h ⟨R, hR, hrR⟩⟩
  obtain ⟨Rbad, hbad, hrbad⟩ := hrb
  have par : ∀ u : Fin n, u ≠ r → ∃ w, T.Adj u w ∧ T.dist r w + 1 = T.dist r u := by
    intro u hu
    obtain ⟨p, hp⟩ := (hT.isConnected.preconnected u r).exists_walk_length_eq_dist
    cases p with
    | nil => exact (hu rfl).elim
    | @cons _ w _ h q =>
      refine ⟨w, h, ?_⟩
      have h1 : T.dist w r ≤ q.length := SimpleGraph.dist_le q
      have h2 : T.dist u r ≤ T.dist u w + T.dist w r := hT.isConnected.dist_triangle
      rw [SimpleGraph.dist_eq_one_iff_adj.2 h] at h2
      rw [SimpleGraph.Walk.length_cons] at hp
      rw [SimpleGraph.dist_comm (u := r), SimpleGraph.dist_comm (u := r)]
      omega
  have hex : ∀ R : Finset (Fin n), ∃ xy : Fin n × Fin n, R ∈ Q → R ≠ Rbad →
      xy.1 ∈ R ∧ xy.2 ∉ R ∧ T.Adj xy.1 xy.2 ∧ T.dist r xy.2 + 1 = T.dist r xy.1 := by
    intro R
    by_cases h : R ∈ Q ∧ R ≠ Rbad
    · obtain ⟨a, ha, hmin⟩ := R.exists_min_image (fun v => T.dist r v) (hne R h.1)
      have har : a ≠ r := fun e => hrbad R h.1 h.2 (e ▸ ha)
      obtain ⟨w, hw, hd⟩ := par a har
      refine ⟨(a, w), fun _ _ => ⟨ha, fun hwR => ?_, hw, hd⟩⟩
      have : T.dist r a ≤ T.dist r w := hmin w hwR
      have hd' : T.dist r w + 1 = T.dist r a := hd
      omega
    · exact ⟨(r, r), fun h1 h2 => (h ⟨h1, h2⟩).elim⟩
  choose g hg using hex
  refine ⟨Rbad, hbad, r, fun R => (g R).1, fun R => (g R).2, hg, ?_⟩
  intro u S hS
  have hsub : S ⊆ Finset.univ.filter (fun w => T.Adj u w) := by
    intro v hv
    simpa using (hS v hv).1
  by_cases hu : u = r
  · have := Finset.card_le_card hsub
    have h1 : (Finset.univ.filter (fun w => T.Adj u w)).card = 1 := by
      subst hu; exact hr1
    omega
  · obtain ⟨w, hw, hd⟩ := par u hu
    have hwS : w ∉ S := by
      intro h
      have := (hS w h).2
      omega
    have : insert w S ⊆ Finset.univ.filter (fun w => T.Adj u w) :=
      Finset.insert_subset (by simpa using hw) hsub
    have := Finset.card_le_card this
    rw [Finset.card_insert_of_notMem hwS] at this
    have : (Finset.univ.filter (fun w => T.Adj u w)).card ≤ k := hdeg u
    omega

lemma numComp_le (F : SimpleGraph (Fin n)) : numComponents F ≤ n := by
  have := Nat.card_le_card_of_surjective F.connectedComponentMk
    (fun c => c.exists_rep)
  simpa [numComponents] using this

lemma exists_special (F : SimpleGraph (Fin n)) (k : ℕ) (M : Finset (Molecule n))
    (hf : 2 ≤ numComponents F)
    (hM : IsThetaDecomp F k ⌈(10 * n : ℝ) / (numComponents F : ℝ)⌉₊ M) :
    ∃ r, Molecule.special r ∈ M := by
  classical
  set f := numComponents F with hfdef
  set θ := ⌈(10 * n : ℝ) / (f : ℝ)⌉₊ with hθ
  have hfn : f ≤ n := numComp_le F
  suffices ∃ v : Fin n, ((Molecule.special v).verts F).card ≤ 2 * θ by
    obtain ⟨v, hv⟩ := this
    obtain ⟨r, hr, _⟩ := hM.2.1 v hv
    exact ⟨r, hr⟩
  by_contra h
  push Not at h
  have hn : 0 < n := by omega
  have h10 : 10 * n ≤ θ * f := by
    have h1 : (10 * n : ℝ) / (f : ℝ) ≤ θ := Nat.le_ceil _
    have h2 : (0 : ℝ) < f := by exact_mod_cast (by omega : 0 < f)
    rw [div_le_iff₀ h2] at h1
    exact_mod_cast h1
  have key : f * (2 * θ + 1) ≤ n := by
    have : ∀ c : F.ConnectedComponent,
        2 * θ + 1 ≤ (Finset.univ.filter fun v => F.connectedComponentMk v = c).card := by
      intro c
      obtain ⟨v, rfl⟩ := c.exists_rep
      have := h v
      refine Nat.le_trans this (Finset.card_le_card (fun w hw => ?_))
      simp [Molecule.verts] at hw ⊢
      exact (SimpleGraph.ConnectedComponent.sound hw).symm
    have hsum := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin n)))
      (t := (Finset.univ : Finset F.ConnectedComponent)) (f := F.connectedComponentMk)
      (fun _ _ => Finset.mem_univ _)
    have h2 := Finset.sum_le_sum (s := (Finset.univ : Finset F.ConnectedComponent))
      (fun c _ => this c)
    rw [← hsum] at h2
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_fin] at h2
    have h3 : Fintype.card F.ConnectedComponent = f := by
      rw [hfdef, numComponents, Nat.card_eq_fintype_card]
    rwa [h3] at h2
  have : f * (2 * θ + 1) = 2 * (θ * f) + f := by ring
  omega

/-! ### Flows from a family of `s`–`t` walks -/

def pairs {α : Type} (l : List α) : List (α × α) := l.zip l.tail

lemma pairs_cons {α : Type} (a b : α) (l : List α) : pairs (a :: b :: l) = (a, b) :: pairs (b :: l) := by
  simp [pairs]

lemma pairs_split {α : Type} (l1 : List α) (b : α) (l2 : List α) :
    pairs (l1 ++ b :: l2) = pairs (l1 ++ [b]) ++ pairs (b :: l2) := by
  induction l1 with
  | nil => simp [pairs]
  | cons a l ih =>
    cases l with
    | nil => simp [pairs]
    | cons c l =>
      simp only [List.cons_append] at ih ⊢
      rw [pairs_cons, pairs_cons, ih]
      rfl

section
variable {α : Type} [DecidableEq α]

lemma sum_count_in (W : Finset α) (v : α) :
    ∀ l : List α, (∀ a ∈ l, a ∈ W) → ∑ u ∈ W, (pairs l).count (u, v) = l.tail.count v := by
  intro l
  induction l with
  | nil => simp [pairs]
  | cons a l ih =>
    cases l with
    | nil => simp [pairs]
    | cons b l =>
      intro h
      have ha : a ∈ W := h a (by simp)
      simp only [pairs_cons, List.count_cons, Finset.sum_add_distrib]
      rw [ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]
      simp only [List.tail_cons, List.count_cons]
      congr 1
      by_cases hb : b = v
      · simp [hb, Finset.sum_ite_eq, ha]
      · simp [hb]

lemma sum_count_out (W : Finset α) (v : α) :
    ∀ l : List α, (∀ a ∈ l, a ∈ W) → ∑ u ∈ W, (pairs l).count (v, u) = l.dropLast.count v := by
  intro l
  induction l with
  | nil => simp [pairs]
  | cons a l ih =>
    cases l with
    | nil => simp [pairs]
    | cons b l =>
      intro h
      have hb : b ∈ W := h b (by simp)
      simp only [pairs_cons, List.count_cons, Finset.sum_add_distrib]
      rw [ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]
      rw [List.dropLast_cons_cons, List.count_cons]
      congr 1
      by_cases ha : a = v
      · simp [ha, Finset.sum_ite_eq, hb]
      · simp [ha]

lemma count_tail_dropLast (l : List α) (s t v : α) (h1 : l.head? = some s) (h2 : l.getLast? = some t)
    : l.tail.count v + (if s = v then 1 else 0) = l.dropLast.count v + (if t = v then 1 else 0) := by
  have e1 : l = s :: l.tail := by
    cases l with
    | nil => simp at h1
    | cons a l => simp at h1; simp [h1]
  have e2 : l = l.dropLast ++ [t] := by
    have hne : l ≠ [] := by rintro rfl; simp at h1
    rw [List.getLast?_eq_some_getLast hne, Option.some.injEq] at h2
    conv_lhs => rw [← List.dropLast_append_getLast hne, h2]
  have c1 : l.count v = l.tail.count v + (if s = v then 1 else 0) := by
    conv_lhs => rw [e1]
    rw [List.count_cons]
    simp
  have c2 : l.count v = l.dropLast.count v + (if t = v then 1 else 0) := by
    conv_lhs => rw [e2]
    rw [List.count_append, List.count_singleton]
    simp
  omega

end

lemma cap_pos_mem {G F : SimpleGraph (Fin n)} {k θ : ℕ} {M : Finset (Molecule n)}
    {Q : Finset (Finset (Fin n))} (a b : EncVtx n) (h : 0 < encCap G F k θ M Q a b) :
    a ∈ encVerts F k M Q ∧ b ∈ encVerts F k M Q ∧ b ≠ EncVtx.s ∧ a ≠ EncVtx.t := by
  classical
  have mn : ∀ z, ¬ RCovered Q z → InL F M Q z ∨ Internal F M z := by
    intro z hz
    by_cases hc : Covered F M z
    · exact Or.inl (Or.inl ⟨hc, hz⟩)
    · by_cases hr : IsNormalRoot M z
      · exact Or.inl (Or.inr hr)
      · exact Or.inr ⟨hc, hr⟩
  cases a <;> cases b <;> simp only [encCap] at h <;> (try omega) <;> split_ifs at h <;>
    (try omega)
  all_goals simp [encVerts]
  all_goals grind

lemma flow_of_walks (G F : SimpleGraph (Fin n)) (k θ : ℕ) (M : Finset (Molecule n))
    (Q : Finset (Finset (Fin n))) (L : List (List (EncVtx n)))
    (h1 : ∀ l ∈ L, l.head? = some EncVtx.s ∧ l.getLast? = some EncVtx.t)
    (hcap : ∀ a b, (L.flatMap pairs).count (a, b) ≤ encCap G F k θ M Q a b) :
    ∃ φ : EncVtx n → EncVtx n → ℝ, IsEncFlow G F k θ M Q φ ∧
      encFlowValue F k M Q φ = (L.length : ℝ) := by
  classical
  set W := encVerts F k M Q with hW
  have harc : ∀ l ∈ L, ∀ p ∈ pairs l, 0 < encCap G F k θ M Q p.1 p.2 := by
    intro l hl p hp
    have : 0 < (L.flatMap pairs).count p := List.count_pos_iff.2 (List.mem_flatMap.2 ⟨l, hl, hp⟩)
    exact lt_of_lt_of_le this (hcap p.1 p.2)
  have hsW : EncVtx.s ∈ W := by simp [hW, encVerts]
  have hmem : ∀ l ∈ L, ∀ a ∈ l, a ∈ W := by
    intro l hl a ha
    have key : ∀ l' : List (EncVtx n), 2 ≤ l'.length → ∀ a ∈ l', ∃ p ∈ pairs l', a = p.1 ∨ a = p.2 := by
      intro l'
      induction l' with
      | nil => simp
      | cons x l' ih =>
        cases l' with
        | nil => simp
        | cons y l' =>
          intro _ a ha
          rw [pairs_cons]
          rcases List.mem_cons.1 ha with rfl | ha
          · exact ⟨_, List.mem_cons_self, Or.inl rfl⟩
          · rcases List.mem_cons.1 ha with rfl | ha'
            · exact ⟨_, List.mem_cons_self, Or.inr rfl⟩
            · have : 2 ≤ (y :: l').length := by
                cases l' with
                | nil => simp at ha'
                | cons _ _ => simp
              obtain ⟨p, hp, h⟩ := ih this a ha
              exact ⟨p, List.mem_cons_of_mem _ hp, h⟩
    have hlen : 2 ≤ l.length := by
      obtain ⟨e1, e2⟩ := h1 l hl
      match l, e1, e2 with
      | [], e1, _ => simp at e1
      | [x], e1, e2 =>
        simp at e1 e2
        rw [e1] at e2
        cases e2
      | _ :: _ :: _, _, _ => simp
    obtain ⟨p, hp, h⟩ := key l hlen a ha
    have := cap_pos_mem _ _ (harc l hl p hp)
    rcases h with rfl | rfl
    exacts [this.1, this.2.1]
  have sin : ∀ v (L' : List (List (EncVtx n))), (∀ l ∈ L', ∀ a ∈ l, a ∈ W) →
      ∑ u ∈ W, (L'.flatMap pairs).count (u, v) = (L'.map fun l => l.tail.count v).sum := by
    intro v L'
    induction L' with
    | nil => simp
    | cons l L' ih =>
      intro h
      simp only [List.flatMap_cons, List.count_append, Finset.sum_add_distrib, List.map_cons,
        List.sum_cons]
      rw [sum_count_in W v l (h l (by simp)), ih (fun l hl => h l (List.mem_cons_of_mem _ hl))]
  have sout : ∀ v (L' : List (List (EncVtx n))), (∀ l ∈ L', ∀ a ∈ l, a ∈ W) →
      ∑ u ∈ W, (L'.flatMap pairs).count (v, u) = (L'.map fun l => l.dropLast.count v).sum := by
    intro v L'
    induction L' with
    | nil => simp
    | cons l L' ih =>
      intro h
      simp only [List.flatMap_cons, List.count_append, Finset.sum_add_distrib, List.map_cons,
        List.sum_cons]
      rw [sum_count_out W v l (h l (by simp)), ih (fun l hl => h l (List.mem_cons_of_mem _ hl))]
  refine ⟨fun a b => (((L.flatMap pairs).count (a, b) : ℕ) : ℝ), ⟨?_, ?_⟩, ?_⟩
  · intro a b
    exact ⟨Nat.cast_nonneg _, Nat.cast_le.2 (hcap a b)⟩
  · intro v _ hs ht
    rw [← Nat.cast_sum, ← Nat.cast_sum, sin v L hmem, sout v L hmem]
    congr 2
    refine List.map_congr_left (fun l hl => ?_)
    have := count_tail_dropLast l _ _ v (h1 l hl).1 (h1 l hl).2
    rw [if_neg (Ne.symm hs), if_neg (Ne.symm ht)] at this
    simpa using this
  · unfold encFlowValue
    have z : ∀ u : EncVtx n, (L.flatMap pairs).count (u, EncVtx.s) = 0 := by
      intro u
      by_contra h
      have h' : 0 < encCap G F k θ M Q u EncVtx.s :=
        lt_of_lt_of_le (Nat.pos_of_ne_zero h) (hcap _ _)
      exact (cap_pos_mem _ _ h').2.2.1 rfl
    simp only [z, Nat.cast_zero, Finset.sum_const_zero, sub_zero]
    rw [← Nat.cast_sum, ← hW, sout EncVtx.s L hmem]
    congr 1
    have : ∀ l ∈ L, l.dropLast.count EncVtx.s = 1 := by
      intro l hl
      have := count_tail_dropLast l _ _ EncVtx.s (h1 l hl).1 (h1 l hl).2
      have t0 : l.tail.count EncVtx.s = 0 := by
        have h := sin EncVtx.s [l] (fun l' hl' => by
          rw [List.mem_singleton] at hl'; rw [hl']; exact hmem l hl)
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_cons, List.map_nil,
          List.sum_cons, List.sum_nil, add_zero] at h
        rw [← h]
        refine Finset.sum_eq_zero (fun u _ => ?_)
        have := List.count_eq_zero.1 (z u)
        exact List.count_eq_zero.2 (fun h => this (List.mem_flatMap.2 ⟨l, hl, h⟩))
      simpa [t0] using this.symm
    rw [List.map_congr_left this]
    simp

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

lemma top_min {F : SimpleGraph (Fin n)} (hF : F.IsAcyclic) {k : ℕ} {M : Finset (Molecule n)}
    (hM : IsMolDecomp F M) {Q : Finset (Finset (Fin n))} (hQ : RegFacts F k M Q)
    {R : Finset (Fin n)} (hR : R ∈ Q) {e p w : Fin n} (he : e ∈ R) (hw : w ∈ R) (hp : p ∉ R)
    (h : Par F M p e) : F.dist e (rho F M w) ≤ F.dist w (rho F M w) := by
  classical
  obtain ⟨μ, hμ, hRμ⟩ := hQ.mol R hR
  have ew := rho_eq hM hμ (hRμ hw)
  obtain ⟨hadj, _, ed⟩ := h
  rw [rho_eq hM hμ (hRμ he)] at ed
  rw [ew]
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
  omega

lemma top_unique {F : SimpleGraph (Fin n)} (hF : F.IsAcyclic) {k : ℕ} {M : Finset (Molecule n)}
    (hM : IsMolDecomp F M) {Q : Finset (Finset (Fin n))} (hQ : RegFacts F k M Q)
    {R : Finset (Fin n)} (hR : R ∈ Q) {e e' p p' : Fin n} (he : e ∈ R) (he' : e' ∈ R)
    (hp : p ∉ R) (hp' : p' ∉ R) (h : Par F M p e) (h' : Par F M p' e') : e = e' := by
  obtain ⟨μ, hμ, hRμ⟩ := hQ.mol R hR
  have a := top_min hF hM hQ hR he he' hp h
  have b := top_min hF hM hQ hR he' he hp' h'
  refine top_le hF hM hQ hR he he' hp h ?_
  rw [rho_eq hM hμ (hRμ he')] at a ⊢
  rw [rho_eq hM hμ (hRμ he)] at b
  omega

/-! ### Counting in forests -/

lemma forest_leaves (H : SimpleGraph (Fin n)) (hH : H.IsAcyclic) :
    ∑ v, (deg H v - 2) ≤ (Finset.univ.filter fun v => deg H v = 1).card := by
  classical
  set r : Fin n → Fin n := fun v => (H.connectedComponentMk v).out with hr
  have reach : ∀ v, H.Reachable v (r v) := by
    intro v
    exact (SimpleGraph.ConnectedComponent.exact (Quot.out_eq (H.connectedComponentMk v))).symm
  have radj : ∀ v w, H.Adj v w → r v = r w := by
    intro v w h
    simp only [hr, SimpleGraph.ConnectedComponent.sound h.reachable]
  set P : Fin n → Fin n → Prop := fun v p => H.Adj v p ∧ H.dist p (r v) + 1 = H.dist v (r v) with hP
  have cnt : ∀ v, (Finset.univ.filter fun p => P v p).card = if v = r v then 0 else 1 := by
    intro v
    split_ifs with h
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro p _ hp
      have := hp.2
      rw [← h, SimpleGraph.dist_self] at this
      omega
    · obtain ⟨q, hq⟩ := (reach v).exists_walk_length_eq_dist
      have : ∃ p, P v p := by
        have key : ∀ (b : Fin n) (q : H.Walk v b), b = r v → q.length = H.dist v (r v) → ∃ p, P v p := by
          intro b q hb hq
          cases q with
          | nil => exact (h hb).elim
          | @cons _ w _ hadj q' =>
            subst hb
            refine ⟨w, hadj, ?_⟩
            have h1 : H.dist w (r v) ≤ q'.length := SimpleGraph.dist_le q'
            rw [SimpleGraph.Walk.length_cons] at hq
            rcases adj_dist hH hadj (reach v) with h2 | h2
            · exact h2
            · omega
        exact key _ q rfl hq
      obtain ⟨p, hp⟩ := this
      refine Finset.card_eq_one.2 ⟨p, ?_⟩
      ext p'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hp'
        have a := hp.2
        have b := hp'.2
        exact par_unique hH hp'.1.symm hp.1.symm (reach v) (by omega) (by omega)
      · rintro rfl; exact hp
  have split : ∀ v, deg H v = (Finset.univ.filter fun p => P v p).card +
      (Finset.univ.filter fun c => P c v).card := by
    intro v
    rw [← Finset.card_union_of_disjoint]
    · unfold deg
      congr 1
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      constructor
      · intro h
        rcases adj_dist hH h (reach v) with h' | h'
        · exact Or.inl ⟨h, h'⟩
        · refine Or.inr ⟨h.symm, ?_⟩
          rw [← radj v w h]; exact h'
      · rintro (h | h)
        exacts [h.1, h.1.symm]
    · rw [Finset.disjoint_filter]
      intro w _ h1 h2
      have a := h1.2
      have b := h2.2
      rw [← radj v w h1.1] at b
      omega
  have swap : ∑ v, (Finset.univ.filter fun c => P c v).card =
      ∑ v, (Finset.univ.filter fun p => P v p).card := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
  have total : ∑ v, deg H v = 2 * ∑ v, (if v = r v then 0 else 1) := by
    rw [Finset.sum_congr rfl (fun v _ => split v), Finset.sum_add_distrib, swap,
      Finset.sum_congr rfl (fun v _ => cnt v)]
    ring
  have iso : ∀ v, deg H v = 0 → v = r v := by
    intro v hv
    by_contra h
    have := split v
    rw [cnt, if_neg h] at this
    omega
  have pt : ∀ v, (deg H v - 2) + 2 * (if v = r v then 0 else 1) + 2 ≤
      deg H v + (if deg H v = 1 then 1 else 0) + 2 * (if v = r v then 0 else 1) +
        2 * (if v = r v then 1 else 0) := by
    intro v
    by_cases h0 : deg H v = 0
    · have := iso v h0
      rw [if_pos this, if_pos this, h0]
      simp
    · split_ifs <;> omega
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun v _ => pt v)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hs
  have two : ∑ _v : Fin n, 2 = 2 * ∑ v, (if v = r v then 0 else 1) +
      2 * ∑ v, (if v = r v then 1 else 0) := by
    rw [← mul_add, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    split_ifs <;> rfl
  rw [Finset.card_filter]
  omega

lemma sum_mul_le {α : Type} [DecidableEq α] (s : Finset α) (S : α → Finset (Fin n)) (m : ℕ)
    (h1 : ∀ a ∈ s, m ≤ (S a).card) (h2 : (s : Set α).PairwiseDisjoint S) : s.card * m ≤ n := by
  have h := Finset.card_le_univ (s.biUnion S)
  rw [Finset.card_biUnion h2, Fintype.card_fin] at h
  have := Finset.sum_le_sum h1
  rw [Finset.sum_const, smul_eq_mul] at this
  omega

/-! ### The explicit flow -/

lemma main (G F : SimpleGraph (Fin n)) (k θ : ℕ) (M : Finset (Molecule n))
    (Q : Finset (Finset (Fin n))) (hFG : F ≤ G) (hF : F.IsAcyclic) (hfeas : Feasible k F)
    (hθ : IsThetaDecomp F k θ M) (hθ1 : 1 ≤ θ) (hQ : RegFacts F k M Q) (hk : 2 ≤ k)
    (Rbad : Finset (Fin n)) (wx yx : Finset (Fin n) → Fin n)
    (hwy : ∀ R ∈ Q, R ≠ Rbad → wx R ∈ R ∧ yx R ∉ R ∧ G.Adj (wx R) (yx R))
    (hcnt : ∀ u, (Q.filter fun R => R ≠ Rbad ∧ yx R = u).card ≤ k - 1) :
    ∃ (φ : EncVtx n → EncVtx n → ℝ) (S Lv : ℕ), IsEncFlow G F k θ M Q φ ∧
      encFlowValue F k M Q φ = (S : ℝ) ∧ Lv * (θ + 1) ≤ n ∧
      (Finset.univ.filter fun r => Molecule.special r ∈ M).card ≤ 1 + Lv + 2 * S := by
  classical
  have hM : IsMolDecomp F M := hθ.1
  -- junctions and their children
  set ch : Fin n → Finset (Fin n) := fun c => Finset.univ.filter fun d => Par F M c d ∧ rho F M d = rho F M c
    with hch
  have junc_sat : ∀ c, Junction F M Q c → deg F c = k + 1 := by
    intro c hc
    obtain ⟨⟨μ, hμ, hcμ⟩, hnr⟩ := hc
    have : ¬ Slack k F c := fun hs => hnr (hQ.slack μ hμ c hcμ hs)
    have := hfeas c
    unfold Slack at *
    omega
  have junc_ch : ∀ c, Junction F M Q c → (ch c).card = k := by
    intro c hc
    have hsat := junc_sat c hc
    obtain ⟨⟨μ, hμ, hcμ⟩, hnr⟩ := hc
    have ec := rho_eq hM hμ hcμ
    have hrc := reach_root (hM.1 μ hμ) hcμ
    have hne : c ≠ μ.root := by
      intro e
      cases hμ' : μ with
      | normal x y =>
        rw [hμ'] at hμ hcμ e
        simp only [Molecule.root] at e
        exact hM.2.2 x y hμ _ hμ (e ▸ hcμ)
      | special r =>
        rw [hμ'] at hμ hcμ e
        simp only [Molecule.root] at e
        have hs := hθ.2.2.2.1 r hμ
        rw [← e] at hs
        exact hnr (hQ.slack _ hμ c hcμ hs)
    have hpar : ∃ p, F.Adj c p ∧ F.dist p μ.root + 1 = F.dist c μ.root := by
      obtain ⟨q, hq⟩ := hrc.exists_walk_length_eq_dist
      have key : ∀ (b : Fin n) (q : F.Walk c b), b = μ.root → q.length = F.dist c μ.root →
          ∃ p, F.Adj c p ∧ F.dist p μ.root + 1 = F.dist c μ.root := by
        intro b q hb hq
        cases q with
        | nil => exact (hne hb).elim
        | @cons _ w _ hadj q' =>
          subst hb
          refine ⟨w, hadj, ?_⟩
          have h1 : F.dist w μ.root ≤ q'.length := SimpleGraph.dist_le q'
          rw [SimpleGraph.Walk.length_cons] at hq
          rcases adj_dist hF hadj hrc with h2 | h2
          · exact h2
          · omega
      exact key _ q rfl hq
    obtain ⟨p, hp, hpd⟩ := hpar
    have hpch : p ∉ ch c := by
      intro h
      simp only [hch, Finset.mem_filter, Finset.mem_univ, true_and] at h
      have := h.1.2.2
      rw [h.2, ec] at this
      omega
    have : (Finset.univ.filter fun d => F.Adj c d) = insert p (ch c) := by
      ext d
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · intro hd
        rcases adj_dist hF hd hrc with h | h
        · left
          refine par_unique hF hd.symm hp.symm hrc ?_ ?_ <;> omega
        · right
          have hdμ := child_mem hF hM hμ hcμ hd h.symm
          have ed := rho_eq hM hμ hdμ
          simp only [hch, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨⟨hd, ⟨μ, hμ, hdμ⟩, ?_⟩, by rw [ed, ec]⟩
          rw [ed]; exact h.symm
      · rintro (rfl | h)
        · exact hp
        · simp only [hch, Finset.mem_filter, Finset.mem_univ, true_and] at h
          exact h.1.1
    have h2 : (Finset.univ.filter fun d => F.Adj c d).card = k + 1 := by
      rw [← hsat]
      unfold deg
      congr
    rw [this, Finset.card_insert_of_notMem hpch] at h2
    omega
  -- default child and entry sets
  set σ : Fin n → Fin n := fun c => if h : (ch c).Nonempty then h.choose else c with hσ
  have σ_mem : ∀ c, Junction F M Q c → σ c ∈ ch c := by
    intro c hc
    have h : (ch c).Nonempty := Finset.card_pos.1 (by rw [junc_ch c hc]; omega)
    simp only [hσ, dif_pos h]
    exact h.choose_spec
  have σ_par : ∀ c, Junction F M Q c → Par F M c (σ c) ∧ rho F M (σ c) = rho F M c := by
    intro c hc
    have := σ_mem c hc
    simpa [hch] using this
  set mr : Fin n → Finset (Fin n) := fun u => Finset.univ.filter fun x => Molecule.normal x u ∈ M
    with hmr
  set E : Fin n → Finset (Fin n) := fun u =>
    if Junction F M Q u then (ch u).erase (σ u) else if ¬ Covered F M u then mr u else ∅ with hE
  have mr_par : ∀ u x, x ∈ mr u → Par F M u x := by
    intro u x hx
    simp only [hmr, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    have hxv : x ∈ (Molecule.normal x u).verts F := by simp [Molecule.verts]
    have hadj : F.Adj x u := hM.1 _ hx
    refine ⟨hadj.symm, ⟨_, hx, hxv⟩, ?_⟩
    rw [rho_eq hM hx hxv]
    simp [Molecule.root, SimpleGraph.dist_eq_one_iff_adj.2 hadj]
  have E_spec : ∀ u d, d ∈ E u → Par F M u d ∧ InL F M Q u ∧ ¬ RCovered Q u ∧
      (Junction F M Q u → d ≠ σ u) := by
    intro u d hd
    simp only [hE] at hd
    split_ifs at hd with h1 h2
    · rw [Finset.mem_erase] at hd
      have := hd.2
      simp only [hch, Finset.mem_filter, Finset.mem_univ, true_and] at this
      exact ⟨this.1, Or.inl h1, h1.2, fun _ => hd.1⟩
    · simp at hd
    · refine ⟨mr_par u d hd, Or.inr ⟨d, by simpa [hmr] using hd⟩, ?_, fun h => (h1 h).elim⟩
      rintro ⟨R, hR, huR⟩
      obtain ⟨μ, hμ, hRμ⟩ := hQ.mol R hR
      exact h2 ⟨μ, hμ, hRμ huR⟩
  set D : Fin n → Finset (Finset (Fin n)) := fun u => Q.filter fun R => R ≠ Rbad ∧ yx R = u with hD
  have memD : ∀ R u, R ∈ D u ↔ R ∈ Q ∧ R ≠ Rbad ∧ yx R = u := by
    intro R u; simp [hD]
  set first : Finset (Fin n) → Option (Fin n) := fun R =>
    if R ∈ Q ∧ R ≠ Rbad then (E (yx R)).toList[(D (yx R)).toList.idxOf R]? else none with hfirst
  have first_spec : ∀ R d, first R = some d → R ∈ Q ∧ R ≠ Rbad ∧ d ∈ E (yx R) := by
    intro R d h
    simp only [hfirst] at h
    split_ifs at h with hc
    exact ⟨hc.1, hc.2, Finset.mem_toList.1 (List.mem_of_getElem? h)⟩
  have first_inj : ∀ R R' d, first R = some d → first R' = some d → yx R = yx R' → R = R' := by
    intro R R' d h h' hy
    obtain ⟨hR, hRb, _⟩ := first_spec R d h
    obtain ⟨hR', hRb', _⟩ := first_spec R' d h'
    simp only [hfirst] at h h'
    rw [if_pos ⟨hR, hRb⟩] at h
    rw [if_pos ⟨hR', hRb'⟩, ← hy] at h'
    have m1 : R ∈ (D (yx R)).toList := Finset.mem_toList.2 ((memD _ _).2 ⟨hR, hRb, rfl⟩)
    have m2 : R' ∈ (D (yx R)).toList := Finset.mem_toList.2 ((memD _ _).2 ⟨hR', hRb', hy.symm⟩)
    obtain ⟨l1, e1⟩ := List.getElem?_eq_some_iff.1 h
    obtain ⟨l2, e2⟩ := List.getElem?_eq_some_iff.1 h'
    have := (Finset.nodup_toList (E (yx R))).getElem_inj_iff.1 (e1.trans e2.symm)
    exact (List.idxOf_inj m1).1 this
  have none_count : ∀ u, ((D u).filter fun R => first R = none).card ≤ (D u).card - (E u).card := by
    intro u
    rw [← Nat.card_Ico]
    refine Finset.card_le_card_of_injOn (fun R => (D u).toList.idxOf R) ?_ ?_
    · intro R hR
      rw [Finset.mem_coe, Finset.mem_filter, memD] at hR
      obtain ⟨⟨hR, hRb, hy⟩, hn⟩ := hR
      simp only [hfirst] at hn
      rw [if_pos ⟨hR, hRb⟩, hy, List.getElem?_eq_none_iff, Finset.length_toList] at hn
      rw [Finset.mem_coe, Finset.mem_Ico]
      refine ⟨hn, ?_⟩
      have : (D u).toList.idxOf R < (D u).toList.length :=
        List.idxOf_lt_length_iff.2 (Finset.mem_toList.2 ((memD _ _).2 ⟨hR, hRb, hy⟩))
      rwa [Finset.length_toList] at this
    · intro R hR R' _ h
      rw [Finset.mem_coe, Finset.mem_filter] at hR
      exact (List.idxOf_inj (Finset.mem_toList.2 hR.1)).1 h
  have junc_first : ∀ R ∈ Q, R ≠ Rbad → Junction F M Q (yx R) → first R ≠ none := by
    intro R hR hRb hj h
    have h1 := none_count (yx R)
    have h2 : (E (yx R)).card = k - 1 := by
      simp only [hE, if_pos hj]
      rw [Finset.card_erase_of_mem (σ_mem _ hj), junc_ch _ hj]
    have h3 : (D (yx R)).card ≤ k - 1 := hcnt _
    have : 0 < ((D (yx R)).filter fun R => first R = none).card :=
      Finset.card_pos.2 ⟨R, Finset.mem_filter.2 ⟨(memD _ _).2 ⟨hR, hRb, rfl⟩, h⟩⟩
    omega
  -- descent
  have desc_ex : ∀ (m : ℕ) (d : Fin n), n - F.dist d (rho F M d) = m → Covered F M d →
      ∃ t, RCovered Q (σ^[t] d) ∧ ∀ s < t, Junction F M Q (σ^[s] d) := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro d hm hd
      by_cases h : RCovered Q d
      · exact ⟨0, h, fun s hs => absurd hs (Nat.not_lt_zero _)⟩
      · have hj : Junction F M Q d := ⟨hd, h⟩
        obtain ⟨hp, hr⟩ := σ_par d hj
        have lt : F.dist (σ d) (rho F M (σ d)) < n := by
          obtain ⟨q, hq, hql⟩ := (reach_rho hM hp.2.1).exists_path_of_dist
          have := hq.length_lt
          rw [Fintype.card_fin] at this
          omega
        have e := hp.2.2
        rw [hr] at e lt
        have : n - F.dist (σ d) (rho F M (σ d)) < m := by
          rw [hr]; omega
        obtain ⟨t, h1, h2⟩ := ih _ this (σ d) rfl hp.2.1
        refine ⟨t + 1, h1, fun s hs => ?_⟩
        cases s with
        | zero => exact hj
        | succ s => exact h2 s (by omega)
  have len_ex : ∀ d : Fin n, ∃ t, Covered F M d →
      RCovered Q (σ^[t] d) ∧ ∀ s < t, Junction F M Q (σ^[s] d) := by
    intro d
    by_cases h : Covered F M d
    · obtain ⟨t, ht⟩ := desc_ex _ d rfl h
      exact ⟨t, fun _ => ht⟩
    · exact ⟨0, fun h' => (h h').elim⟩
  choose len hlen using len_ex
  have reg_ex : ∀ v : Fin n, ∃ R : Finset (Fin n), RCovered Q v → R ∈ Q ∧ v ∈ R := by
    intro v
    by_cases h : RCovered Q v
    · obtain ⟨R, hR⟩ := h
      exact ⟨R, fun _ => hR⟩
    · exact ⟨∅, fun h' => (h h').elim⟩
  choose reg hreg using reg_ex
  set nxt : Finset (Fin n) → Option (Finset (Fin n)) := fun R =>
    (first R).map fun d => reg (σ^[len d] d) with hnxt
  -- the nodes of a descent
  set nd : Finset (Fin n) → Fin n → ℕ → Fin n := fun R d t =>
    match t with
    | 0 => yx R
    | s + 1 => σ^[s] d with hnd
  have chain_par : ∀ R d, first R = some d → ∀ t ≤ len d,
      Par F M (nd R d t) (σ^[t] d) ∧ InL F M Q (nd R d t) ∧ ¬ RCovered Q (nd R d t) := by
    intro R d h t ht
    obtain ⟨_, _, hd⟩ := first_spec R d h
    obtain ⟨hp, hL, hnc, _⟩ := E_spec _ _ hd
    cases t with
    | zero => exact ⟨hp, hL, hnc⟩
    | succ s =>
      have hj := (hlen d hp.2.1).2 s (by omega)
      refine ⟨?_, Or.inl hj, hj.2⟩
      rw [Function.iterate_succ_apply']
      exact (σ_par _ hj).1
  have desc_dist : ∀ d, Covered F M d → ∀ t ≤ len d,
      rho F M (σ^[t] d) = rho F M d ∧ F.dist (σ^[t] d) (rho F M d) = F.dist d (rho F M d) + t := by
    intro d hd t
    induction t with
    | zero => intro _; simp
    | succ t ih =>
      intro ht
      obtain ⟨h1, h2⟩ := ih (by omega)
      have hj := (hlen d hd).2 t (by omega)
      obtain ⟨hp, hr⟩ := σ_par _ hj
      rw [Function.iterate_succ_apply']
      refine ⟨hr.trans h1, ?_⟩
      have := hp.2.2
      rw [hr, h1, h2] at this
      omega
  have desc_claim : ∀ (i j : ℕ) (R R' : Finset (Fin n)) (d d' : Fin n), first R = some d →
      first R' = some d' → (∀ s < i, Junction F M Q (σ^[s] d)) →
      (∀ s < j, Junction F M Q (σ^[s] d')) → σ^[i] d = σ^[j] d' → R = R' := by
    have base : ∀ (j : ℕ) (R R' : Finset (Fin n)) (d d' : Fin n), first R = some d →
        first R' = some d' → (∀ s < j, Junction F M Q (σ^[s] d')) → d = σ^[j] d' → R = R' := by
      intro j R R' d d' h h' hj e
      obtain ⟨_, _, hd⟩ := first_spec R d h
      obtain ⟨_, _, hd'⟩ := first_spec R' d' h'
      obtain ⟨hp, _, hnc, hns⟩ := E_spec _ _ hd
      obtain ⟨hp', _⟩ := E_spec _ _ hd'
      cases j with
      | zero =>
        simp only [Function.iterate_zero, id_eq] at e
        subst e
        exact first_inj R R' d h h' (par_uniq hF hM hp hp')
      | succ j =>
        have hc := hj j (by omega)
        rw [Function.iterate_succ_apply'] at e
        have hpc := (σ_par _ hc).1
        rw [← e] at hpc
        have ey := par_uniq hF hM hp hpc
        have := hns (ey ▸ hc)
        rw [ey] at this
        exact (this e).elim
    intro i
    induction i with
    | zero =>
      intro j R R' d d' h h' _ hj e
      exact base j R R' d d' h h' hj e
    | succ i ih =>
      intro j R R' d d' h h' hi hj e
      cases j with
      | zero => exact (base (i+1) R' R d' d h' h hi e.symm).symm
      | succ j =>
        have c1 := hi i (by omega)
        have c2 := hj j (by omega)
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply'] at e
        have p1 := (σ_par _ c1).1
        have p2 := (σ_par _ c2).1
        rw [← e] at p2
        exact ih j R R' d d' h h' (fun s hs => hi s (by omega)) (fun s hs => hj s (by omega))
          (par_uniq hF hM p1 p2)
  have nxt_spec : ∀ R R', nxt R = some R' → ∃ d, first R = some d ∧ R' ∈ Q ∧ σ^[len d] d ∈ R' ∧
      nd R d (len d) ∉ R' ∧ Par F M (nd R d (len d)) (σ^[len d] d) := by
    intro R R' h
    simp only [hnxt, Option.map_eq_some_iff] at h
    obtain ⟨d, hd, rfl⟩ := h
    obtain ⟨_, _, hdE⟩ := first_spec R d hd
    have hcov := (E_spec _ _ hdE).1.2.1
    have h1 := hreg _ (hlen d hcov).1
    obtain ⟨hp, _, hnc⟩ := chain_par R d hd (len d) le_rfl
    exact ⟨d, hd, h1.1, h1.2, fun h => hnc ⟨_, h1.1, h⟩, hp⟩
  have nxt_of_first : ∀ R d, first R = some d → nxt R = some (reg (σ^[len d] d)) := by
    intro R d h
    simp only [hnxt, h, Option.map_some]
  have nxt_none : ∀ R, nxt R = none ↔ first R = none := by
    intro R
    simp only [hnxt, Option.map_eq_none_iff]
  have nxt_inj : ∀ R1 R2 R', nxt R1 = some R' → nxt R2 = some R' → R1 = R2 := by
    intro R1 R2 R' h1 h2
    obtain ⟨d1, f1, hR', m1, n1, p1⟩ := nxt_spec R1 R' h1
    obtain ⟨d2, f2, _, m2, n2, p2⟩ := nxt_spec R2 R' h2
    have e := top_unique hF hM hQ hR' m1 m2 n1 n2 p1 p2
    have c1 := (E_spec _ _ (first_spec R1 d1 f1).2.2).1.2.1
    have c2 := (E_spec _ _ (first_spec R2 d2 f2).2.2).1.2.1
    exact desc_claim _ _ R1 R2 d1 d2 f1 f2 (hlen d1 c1).2 (hlen d2 c2).2 e
  set Start : Finset (Fin n) → Prop := fun R => R ∈ Q ∧ ∃ r, Molecule.special r ∈ M ∧ r ∈ R
    with hStart
  have nxt_start : ∀ R R', Start R' → nxt R ≠ some R' := by
    intro R R' hs h
    obtain ⟨d, _, hR', m, nm, hp⟩ := nxt_spec R R' h
    obtain ⟨_, r, hr, hrR⟩ := hs
    obtain ⟨μ, hμ, hRμ⟩ := hQ.mol R' hR'
    have hrv : r ∈ (Molecule.special r).verts F := by simp [Molecule.verts]
    have e := mol_unique hM hμ hr (hRμ hrR) hrv
    have er : rho F M r = r := by rw [rho_eq hM hr hrv]; rfl
    have a := top_min hF hM hQ hR' m hrR nm hp
    have : σ^[len d] d = r := by
      refine top_le hF hM hQ hR' m hrR nm hp ?_
      rw [er] at a ⊢
      simp only [SimpleGraph.dist_self] at a ⊢
      omega
    have b := hp.2.2
    rw [this, er, SimpleGraph.dist_self] at b
    omega
  -- orbits
  set o : Finset (Fin n) → ℕ → Option (Finset (Fin n)) := fun R i =>
    (fun x : Option (Finset (Fin n)) => x.bind nxt)^[i] (some R) with ho
  have o_zero : ∀ R, o R 0 = some R := fun R => rfl
  have o_succ : ∀ R i, o R (i+1) = (o R i).bind nxt := by
    intro R i
    simp only [ho, Function.iterate_succ_apply']
  have o_disj : ∀ (i j : ℕ) (R0 R1 R : Finset (Fin n)), Start R0 → Start R1 → o R0 i = some R →
      o R1 j = some R → R0 = R1 ∧ i = j := by
    intro i
    induction i with
    | zero =>
      intro j R0 R1 R h0 h1 e0 e1
      rw [o_zero, Option.some.injEq] at e0
      subst e0
      cases j with
      | zero =>
        rw [o_zero, Option.some.injEq] at e1
        exact ⟨e1.symm, rfl⟩
      | succ j =>
        rw [o_succ, Option.bind_eq_some_iff] at e1
        obtain ⟨a, _, ha⟩ := e1
        exact (nxt_start a R0 h0 ha).elim
    | succ i ih =>
      intro j R0 R1 R h0 h1 e0 e1
      rw [o_succ, Option.bind_eq_some_iff] at e0
      obtain ⟨a, ha0, ha⟩ := e0
      cases j with
      | zero =>
        rw [o_zero, Option.some.injEq] at e1
        subst e1
        exact (nxt_start a R1 h1 ha).elim
      | succ j =>
        rw [o_succ, Option.bind_eq_some_iff] at e1
        obtain ⟨b, hb1, hb⟩ := e1
        have := nxt_inj a b R ha hb
        subst this
        obtain ⟨x, y⟩ := ih j R0 R1 a h0 h1 ha0 hb1
        exact ⟨x, by omega⟩
  have walk_ex : ∀ R0, Start R0 → ∃ (vs : List (Finset (Fin n))) (e : Finset (Fin n)),
      (∀ i (h : i < vs.length), o R0 i = some vs[i]) ∧ e ∈ vs ∧ e ∈ Q ∧ nxt e = none ∧
      (∀ R ∈ vs, R ∈ Q ∧ (nxt R = none → R = e)) ∧ vs.head? = some R0 ∧
      (∀ A : Finset (Fin n) → List (EncVtx n × EncVtx n), ∀ seg : Finset (Fin n) → List (EncVtx n),
        ∀ v : EncVtx n, (∀ R, (seg R).head? = some (EncVtx.minusRegion R)) →
        (∀ R R', nxt R = some R' → pairs (seg R ++ [EncVtx.minusRegion R']) = A R) →
        (pairs (seg e ++ [v]) = A e) →
        pairs (vs.flatMap seg ++ [v, EncVtx.t]) = vs.flatMap A ++ [(v, EncVtx.t)] ∧
        (vs.flatMap seg ++ [v, EncVtx.t]).head? = some (EncVtx.minusRegion R0)) := by
    intro R0 hs
    have term_ex : ∃ N, o R0 N = none := by
      by_contra h
      push Not at h
      have : ∀ i, ∃ R, o R0 i = some R := fun i => Option.ne_none_iff_exists'.1 (h i)
      choose g hg using this
      have : Function.Injective g := by
        intro i j hij
        exact (o_disj i j R0 R0 (g i) hs hs (hg i) (by rw [hij]; exact hg j)).2
      exact not_injective_infinite_finite g this
    have build : ∀ (N : ℕ) (R : Finset (Fin n)), R ∈ Q →
        (fun x : Option (Finset (Fin n)) => x.bind nxt)^[N] (some R) = none →
        ∃ (vs : List (Finset (Fin n))) (e : Finset (Fin n)),
        (∀ i (h : i < vs.length), o R i = some vs[i]) ∧ e ∈ vs ∧ e ∈ Q ∧ nxt e = none ∧
        (∀ R ∈ vs, R ∈ Q ∧ (nxt R = none → R = e)) ∧ vs.head? = some R ∧
        (∀ A : Finset (Fin n) → List (EncVtx n × EncVtx n), ∀ seg : Finset (Fin n) → List (EncVtx n),
          ∀ v : EncVtx n, (∀ R, (seg R).head? = some (EncVtx.minusRegion R)) →
          (∀ R R', nxt R = some R' → pairs (seg R ++ [EncVtx.minusRegion R']) = A R) →
          (pairs (seg e ++ [v]) = A e) →
          pairs (vs.flatMap seg ++ [v, EncVtx.t]) = vs.flatMap A ++ [(v, EncVtx.t)] ∧
          (vs.flatMap seg ++ [v, EncVtx.t]).head? = some (EncVtx.minusRegion R)) := by
      intro N
      induction N with
      | zero => intro R _ h; simp at h
      | succ N ih =>
        intro R hR h
        rw [Function.iterate_succ_apply] at h
        simp only [Option.bind_some] at h
        cases hn : nxt R with
        | none =>
          refine ⟨[R], R, ?_, by simp, hR, hn, ?_, rfl, ?_⟩
          · intro i hi
            have : i = 0 := by simpa using hi
            subst this
            rfl
          · intro R' hR'
            rw [List.mem_singleton] at hR'
            subst hR'
            exact ⟨hR, fun _ => rfl⟩
          · intro A seg v hseg _ hlast
            simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
            refine ⟨?_, ?_⟩
            · rw [pairs_split, hlast]
              rfl
            · rw [List.head?_append, hseg]; rfl
        | some R' =>
          rw [hn] at h
          obtain ⟨_, _, hR', _⟩ := nxt_spec R R' hn
          obtain ⟨vs, e, h1, h2, h3, h4, h5, h6, h7⟩ := ih R' hR' h
          refine ⟨R :: vs, e, ?_, List.mem_cons_of_mem _ h2, h3, h4, ?_, rfl, ?_⟩
          · intro i hi
            cases i with
            | zero => rfl
            | succ i =>
              have := h1 i (by simpa using hi)
              rw [List.getElem_cons_succ, ← this]
              simp only [ho, Function.iterate_succ_apply, Option.bind_some, hn]
          · intro X hX
            rcases List.mem_cons.1 hX with rfl | hX
            · exact ⟨hR, fun h => by rw [hn] at h; cases h⟩
            · exact h5 X hX
          · intro A seg v hseg hstep hlast
            obtain ⟨i1, i2⟩ := h7 A seg v hseg hstep hlast
            simp only [List.flatMap_cons, List.append_assoc]
            refine ⟨?_, ?_⟩
            · cases hl : vs.flatMap seg ++ [v, EncVtx.t] with
              | nil => simp at hl
              | cons a l =>
                rw [hl] at i1 i2
                simp only [List.head?_cons, Option.some.injEq] at i2
                subst i2
                rw [pairs_split, hstep R R' hn, i1]
            · rw [List.head?_append, hseg]; rfl
    obtain ⟨N, hN⟩ := term_ex
    exact build N R0 hs.1 hN
  -- terminals
  set term : Finset (Fin n) → Option (EncVtx n) := fun R =>
    if R ∈ Q ∧ R ≠ Rbad ∧ first R = none then
      (if Slack k F (yx R) then some (EncVtx.plusNode (yx R))
        else if RCovered Q (yx R) then some (EncVtx.plusRegion (reg (yx R))) else none)
    else none with hterm
  have term_spec : ∀ R v, term R = some v → R ∈ Q ∧ R ≠ Rbad ∧ first R = none ∧
      ((v = EncVtx.plusNode (yx R) ∧ Slack k F (yx R)) ∨
        (v = EncVtx.plusRegion (reg (yx R)) ∧ ¬ Slack k F (yx R) ∧ RCovered Q (yx R))) := by
    intro R v h
    simp only [hterm] at h
    split_ifs at h with h1 h2 h3
    · rw [Option.some.injEq] at h
      exact ⟨h1.1, h1.2.1, h1.2.2, Or.inl ⟨h.symm, h2⟩⟩
    · rw [Option.some.injEq] at h
      exact ⟨h1.1, h1.2.1, h1.2.2, Or.inr ⟨h.symm, h2, h3⟩⟩
  -- the arcs used by a region
  set seg : Finset (Fin n) → List (EncVtx n) := fun R =>
    EncVtx.minusRegion R ::
      (match first R with
        | some d => (List.range (len d + 1)).map fun t => EncVtx.minusNode (nd R d t)
        | none => []) with hseg
  set A : Finset (Fin n) → List (EncVtx n × EncVtx n) := fun R =>
    match first R with
    | some d => (EncVtx.minusRegion R, EncVtx.minusNode (nd R d 0)) ::
        ((List.range (len d)).map (fun t =>
            (EncVtx.minusNode (nd R d t), EncVtx.minusNode (nd R d (t+1)))) ++
          [(EncVtx.minusNode (nd R d (len d)), EncVtx.minusRegion (reg (σ^[len d] d)))])
    | none => [(EncVtx.minusRegion R, (term R).getD EncVtx.s)] with hA
  have pairs_range : ∀ (f : ℕ → EncVtx n) (z : EncVtx n) (m : ℕ),
      pairs ((List.range (m+1)).map f ++ [z]) =
        (List.range m).map (fun t => (f t, f (t+1))) ++ [(f m, z)] := by
    intro f z m
    induction m generalizing z with
    | zero => simp [pairs]
    | succ m ih =>
      rw [List.range_succ, List.map_append, List.map_cons, List.map_nil, List.append_assoc,
        List.singleton_append, pairs_split, ih]
      rw [List.range_succ (n := m), List.map_append]
      rfl
  have A_step : ∀ R R', nxt R = some R' → pairs (seg R ++ [EncVtx.minusRegion R']) = A R := by
    intro R R' h
    obtain ⟨d, hd, _⟩ := nxt_spec R R' h
    have e : R' = reg (σ^[len d] d) := by
      rw [nxt_of_first R d hd, Option.some.injEq] at h
      exact h.symm
    subst e
    simp only [hseg, hA, hd, List.cons_append]
    have : (List.range (len d + 1)).map (fun t => EncVtx.minusNode (nd R d t)) =
        EncVtx.minusNode (nd R d 0) ::
          ((List.range (len d + 1)).map (fun t => EncVtx.minusNode (nd R d t))).tail := by
      rw [List.range_succ_eq_map]; rfl
    rw [this, List.cons_append, pairs_cons, ← List.cons_append, ← this, pairs_range]
  have A_last : ∀ e v, nxt e = none → term e = some v → pairs (seg e ++ [v]) = A e := by
    intro e v h1 h2
    rw [nxt_none] at h1
    simp only [hseg, hA, h1, h2]
    rfl
  -- membership in `A`
  have A_mem : ∀ R p, p ∈ A R →
      (p.1 = EncVtx.minusRegion R) ∨
      (∃ d, first R = some d ∧ ∃ t < len d, p.1 = EncVtx.minusNode (nd R d t) ∧
        p.2 = EncVtx.minusNode (σ^[t] d)) ∨
      (∃ d, first R = some d ∧ p.1 = EncVtx.minusNode (nd R d (len d)) ∧
        p.2 = EncVtx.minusRegion (reg (σ^[len d] d))) := by
    intro R p hp
    simp only [hA] at hp
    cases hf : first R with
    | none =>
      rw [hf] at hp
      simp only [List.mem_singleton] at hp
      left; rw [hp]
    | some d =>
      rw [hf] at hp
      simp only [List.mem_cons, List.mem_append, List.mem_map, List.mem_range,
        List.not_mem_nil, or_false] at hp
      rcases hp with rfl | ⟨t, ht, rfl⟩ | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl ⟨d, rfl, t, ht, rfl, rfl⟩)
      · exact Or.inr (Or.inr ⟨d, rfl, rfl, rfl⟩)
  have first_cov : ∀ R d, first R = some d → Covered F M d := fun R d h =>
    (E_spec _ _ (first_spec R d h).2.2).1.2.1
  have A_disj : ∀ R R' p, p ∈ A R → p ∈ A R' → R = R' := by
    intro R R' p h h'
    have noreg : ∀ (X : Finset (Fin n)) (p : EncVtx n × EncVtx n), p ∈ A X →
        ∀ Y, p.1 = EncVtx.minusRegion Y → Y = X := by
      intro X p hp Y hY
      rcases A_mem X p hp with h | ⟨d, _, t, _, h, _⟩ | ⟨d, _, h, _⟩
      · rw [hY] at h; exact EncVtx.minusRegion.inj h
      · rw [hY] at h; cases h
      · rw [hY] at h; cases h
    rcases A_mem R p h with h1 | ⟨d, hd, t, ht, h1, h2⟩ | ⟨d, hd, h1, h2⟩
    · exact noreg R' p h' R h1
    · rcases A_mem R' p h' with h3 | ⟨d', hd', t', ht', h3, h4⟩ | ⟨d', hd', h3, h4⟩
      · rw [h1] at h3; cases h3
      · rw [h2] at h4
        have e := EncVtx.minusNode.inj h4
        exact desc_claim t t' R R' d d' hd hd'
          (fun s hs => (hlen d (first_cov R d hd)).2 s (by omega))
          (fun s hs => (hlen d' (first_cov R' d' hd')).2 s (by omega)) e
      · rw [h2] at h4; cases h4
    · rcases A_mem R' p h' with h3 | ⟨d', hd', t', ht', h3, h4⟩ | ⟨d', hd', h3, h4⟩
      · rw [h1] at h3; cases h3
      · rw [h2] at h4; cases h4
      · rw [h2] at h4
        have e := EncVtx.minusRegion.inj h4
        refine nxt_inj R R' _ (nxt_of_first R d hd) ?_
        rw [e]
        exact nxt_of_first R' d' hd'
  have A_nodup : ∀ R, (A R).Nodup := by
    intro R
    simp only [hA]
    cases hf : first R with
    | none => simp
    | some d =>
      have hcov := first_cov R d hf
      simp only []
      rw [List.nodup_cons]
      refine ⟨?_, ?_⟩
      · simp
      · rw [List.nodup_append]
        refine ⟨?_, by simp, ?_⟩
        · refine List.Nodup.map_on ?_ List.nodup_range
          intro a ha b hb hab
          rw [List.mem_range] at ha hb
          have e := EncVtx.minusNode.inj (Prod.mk.inj hab).2
          have e' : σ^[a] d = σ^[b] d := e
          have h1 := (desc_dist d hcov a (by omega)).2
          have h2 := (desc_dist d hcov b (by omega)).2
          rw [e'] at h1
          omega
        · intro a ha b hb hab
          rw [List.mem_map] at ha
          rw [List.mem_singleton] at hb
          obtain ⟨t, _, rfl⟩ := ha
          rw [hb] at hab
          have := (Prod.mk.inj hab).2
          cases this
  have A_ne : ∀ R p, R ∈ Q → ((∃ R', nxt R = some R') ∨ ∃ v, term R = some v) → p ∈ A R →
      0 < encCap G F k θ M Q p.1 p.2 ∧ p.1 ≠ EncVtx.s ∧ p.2 ≠ EncVtx.t := by
    intro R p hR hgood hp
    cases hf : first R with
    | none =>
      simp only [hA, hf, List.mem_singleton] at hp
      have : ∃ v, term R = some v := by
        rcases hgood with ⟨R', h⟩ | h
        · rw [(nxt_none R).2 hf] at h; cases h
        · exact h
      obtain ⟨v, hv⟩ := this
      rw [hv] at hp
      simp only [Option.getD_some] at hp
      subst hp
      obtain ⟨_, hRb, _, h⟩ := term_spec R v hv
      obtain ⟨w1, w2, w3⟩ := hwy R hR hRb
      rcases h with ⟨rfl, hs⟩ | ⟨rfl, hs, hc⟩
      · refine ⟨?_, by simp, by simp⟩
        simp only [encCap]
        rw [if_pos ⟨hR, wx R, w1, w2, w3, hs⟩]
        omega
      · refine ⟨?_, by simp, by simp⟩
        have h1 := hreg _ hc
        have hsat : Saturated k F (yx R) := by
          have := hfeas (yx R)
          unfold Saturated Slack at *
          omega
        simp only [encCap]
        rw [if_pos ⟨hR, h1.1, wx R, w1, yx R, h1.2, w2, w3, hsat⟩]
        omega
    | some d =>
      have hcov := first_cov R d hf
      obtain ⟨_, hRb, hdE⟩ := first_spec R d hf
      obtain ⟨w1, w2, w3⟩ := hwy R hR hRb
      simp only [hA, hf, List.mem_cons, List.mem_append, List.mem_map, List.mem_range,
        List.not_mem_nil, or_false] at hp
      rcases hp with rfl | ⟨t, ht, rfl⟩ | rfl
      · refine ⟨?_, by simp, by simp⟩
        simp only [encCap]
        rw [if_pos]
        · omega
        exact ⟨hR, (E_spec _ _ hdE).2.2.1, wx R, w1, w2, w3⟩
      · refine ⟨?_, by simp, by simp⟩
        obtain ⟨hp, hL, _⟩ := chain_par R d hf t (by omega)
        have hj := (hlen d hcov).2 t ht
        simp only [encCap]
        rw [if_pos]
        · omega
        exact ⟨hL, hj.2, hp.1, par_below hM hp⟩
      · refine ⟨?_, by simp, by simp⟩
        obtain ⟨hp, hL, _⟩ := chain_par R d hf (len d) le_rfl
        have h1 := hreg _ (hlen d hcov).1
        simp only [encCap]
        rw [if_pos]
        · omega
        exact ⟨hL, h1.1, _, h1.2, hp.1, par_below hM hp⟩
  -- the start regions
  set S0 : Finset (Finset (Fin n)) := Q.filter fun R => ∃ r, Molecule.special r ∈ M ∧ r ∈ R with hS0
  have memS0 : ∀ R, R ∈ S0 ↔ Start R := by
    intro R; simp [hS0, hStart]
  have walk_ex' : ∀ R0, ∃ (vs : List (Finset (Fin n))) (e : Finset (Fin n)), Start R0 →
      (∀ i (h : i < vs.length), o R0 i = some vs[i]) ∧ e ∈ vs ∧ e ∈ Q ∧ nxt e = none ∧
      (∀ R ∈ vs, R ∈ Q ∧ (nxt R = none → R = e)) ∧ vs.head? = some R0 ∧
      (∀ A : Finset (Fin n) → List (EncVtx n × EncVtx n), ∀ seg : Finset (Fin n) → List (EncVtx n),
        ∀ v : EncVtx n, (∀ R, (seg R).head? = some (EncVtx.minusRegion R)) →
        (∀ R R', nxt R = some R' → pairs (seg R ++ [EncVtx.minusRegion R']) = A R) →
        (pairs (seg e ++ [v]) = A e) →
        pairs (vs.flatMap seg ++ [v, EncVtx.t]) = vs.flatMap A ++ [(v, EncVtx.t)] ∧
        (vs.flatMap seg ++ [v, EncVtx.t]).head? = some (EncVtx.minusRegion R0)) := by
    intro R0
    by_cases h : Start R0
    · obtain ⟨vs, e, he⟩ := walk_ex R0 h
      exact ⟨vs, e, fun _ => he⟩
    · exact ⟨[], ∅, fun h' => (h h').elim⟩
  choose vs en hw using walk_ex'
  have en_reach : ∀ R0, Start R0 → ∃ i, o R0 i = some (en R0) := by
    intro R0 h
    obtain ⟨h1, h2, _⟩ := hw R0 h
    obtain ⟨i, hi, e⟩ := List.getElem_of_mem h2
    exact ⟨i, by rw [h1 i hi, e]⟩
  have en_inj : Set.InjOn en (S0 : Set (Finset (Fin n))) := by
    intro a ha b hb hab
    rw [Finset.mem_coe, memS0] at ha hb
    obtain ⟨i, hi⟩ := en_reach a ha
    obtain ⟨j, hj⟩ := en_reach b hb
    rw [← hab] at hj
    exact (o_disj i j a b _ ha hb hi hj).1
  set En := S0.image en with hEn
  have En_spec : ∀ R ∈ En, R ∈ Q ∧ nxt R = none := by
    intro R hR
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hR
    obtain ⟨_, _, h3, h4, _⟩ := hw a ((memS0 a).1 ha)
    exact ⟨h3, h4⟩
  set Av : EncVtx n → Finset (Finset (Fin n)) := fun v => En.filter fun R => term R = some v with hAv
  have acc_ex : ∀ ov : Option (EncVtx n), ∃ B : Finset (Finset (Fin n)),
      (∀ v, ov = some v → B ⊆ Av v ∧ B.card = min (Av v).card (encCap G F k θ M Q v EncVtx.t)) ∧
      (ov = none → B = ∅) := by
    intro ov
    cases ov with
    | none => exact ⟨∅, fun v h => (Option.some_ne_none v h.symm).elim, fun _ => rfl⟩
    | some v =>
      obtain ⟨B, h1, h2⟩ := Finset.exists_subset_card_eq
        (min_le_left (Av v).card (encCap G F k θ M Q v EncVtx.t))
      refine ⟨B, fun v' h => ?_, fun h => by cases h⟩
      rw [Option.some.injEq] at h
      subst h
      exact ⟨h1, h2⟩
  choose acc hacc using acc_ex
  set T := En.image term with hT
  set Acc := T.biUnion acc with hAcc
  have acc_term : ∀ ov, ∀ R ∈ acc ov, R ∈ En ∧ term R = ov ∧ ∃ v, ov = some v := by
    intro ov R hR
    cases ov with
    | none =>
      rw [(hacc none).2 rfl] at hR
      simp at hR
    | some v =>
      have := ((hacc (some v)).1 v rfl).1 hR
      simp only [hAv, Finset.mem_filter] at this
      exact ⟨this.1, this.2, v, rfl⟩
  have Acc_spec : ∀ R ∈ Acc, R ∈ En ∧ (∃ v, term R = some v) ∧ R ∈ acc (term R) := by
    intro R hR
    obtain ⟨ov, _, h⟩ := Finset.mem_biUnion.1 hR
    obtain ⟨h1, h2, v, hv⟩ := acc_term ov R h
    exact ⟨h1, ⟨v, h2.trans hv⟩, h2 ▸ h⟩
  have Acc_card : Acc.card = ∑ ov ∈ T, (acc ov).card := by
    refine Finset.card_biUnion (fun a _ b _ hab => ?_)
    rw [Function.onFun, Finset.disjoint_left]
    intro R h1 h2
    exact hab ((acc_term a R h1).2.1.symm.trans (acc_term b R h2).2.1)
  set P := S0.filter fun R0 => en R0 ∈ Acc with hPdef
  have Pcard : P.card = Acc.card := by
    have : P.image en = Acc := by
      ext R
      simp only [Finset.mem_image, hPdef, Finset.mem_filter]
      constructor
      · rintro ⟨a, ⟨_, h⟩, rfl⟩; exact h
      · intro h
        obtain ⟨a, ha, e⟩ := Finset.mem_image.1 (Acc_spec R h).1
        exact ⟨a, ⟨ha, e ▸ h⟩, e⟩
    rw [← this, Finset.card_image_of_injOn]
    exact en_inj.mono (Finset.coe_subset.2 (Finset.filter_subset _ _))
  set tv : Finset (Fin n) → EncVtx n := fun R0 => (term (en R0)).getD EncVtx.s with htv
  set path : Finset (Fin n) → List (EncVtx n) := fun R0 =>
    EncVtx.s :: ((vs R0).flatMap seg ++ [tv R0, EncVtx.t]) with hpath
  set B : Finset (Fin n) → List (EncVtx n × EncVtx n) := fun R0 =>
    (EncVtx.s, EncVtx.minusRegion R0) :: (vs R0).flatMap A with hB
  have P_spec : ∀ R0 ∈ P, Start R0 ∧ term (en R0) = some (tv R0) ∧ en R0 ∈ acc (some (tv R0)) := by
    intro R0 h
    rw [hPdef, Finset.mem_filter] at h
    obtain ⟨_, ⟨v, hv⟩, h3⟩ := Acc_spec _ h.2
    have : tv R0 = v := by simp only [htv, hv, Option.getD_some]
    rw [this]
    refine ⟨(memS0 _).1 h.1, hv, ?_⟩
    rwa [hv] at h3
  have tv_plus : ∀ R0 ∈ P, (∃ u, tv R0 = EncVtx.plusNode u) ∨ ∃ L, tv R0 = EncVtx.plusRegion L := by
    intro R0 h
    obtain ⟨_, h2, _⟩ := P_spec R0 h
    rcases (term_spec _ _ h2).2.2.2 with h | h
    exacts [Or.inl ⟨_, h.1⟩, Or.inr ⟨_, h.1⟩]
  have path_pairs : ∀ R0 ∈ P, pairs (path R0) = B R0 ++ [(tv R0, EncVtx.t)] ∧
      (path R0).head? = some EncVtx.s ∧ (path R0).getLast? = some EncVtx.t := by
    intro R0 h
    obtain ⟨hs, h2, _⟩ := P_spec R0 h
    obtain ⟨_, _, _, h4, _, _, h7⟩ := hw R0 hs
    obtain ⟨i1, i2⟩ := h7 A seg (tv R0) (fun R => rfl) A_step (A_last _ _ h4 h2)
    refine ⟨?_, rfl, ?_⟩
    · simp only [hpath, hB]
      cases hl : (vs R0).flatMap seg ++ [tv R0, EncVtx.t] with
      | nil => simp at hl
      | cons a l =>
        rw [hl] at i1 i2
        simp only [List.head?_cons, Option.some.injEq] at i2
        subst i2
        rw [pairs_cons, i1]
        rfl
    · have : path R0 = (EncVtx.s :: ((vs R0).flatMap seg ++ [tv R0])) ++ [EncVtx.t] := by
        simp [hpath]
      rw [this, List.getLast?_concat]
  have vs_good : ∀ R0 ∈ P, ∀ R ∈ vs R0, R ∈ Q ∧ ((∃ R', nxt R = some R') ∨ ∃ v, term R = some v) := by
    intro R0 h R hR
    obtain ⟨hs, h2, _⟩ := P_spec R0 h
    obtain ⟨_, _, _, _, h5, _⟩ := hw R0 hs
    refine ⟨(h5 R hR).1, ?_⟩
    cases hn : nxt R with
    | some R' => exact Or.inl ⟨R', rfl⟩
    | none =>
      rw [(h5 R hR).2 hn]
      exact Or.inr ⟨_, h2⟩
  have B_spec : ∀ R0 ∈ P, ∀ p ∈ B R0, 0 < encCap G F k θ M Q p.1 p.2 ∧ p.2 ≠ EncVtx.t := by
    intro R0 h p hp
    rcases List.mem_cons.1 hp with rfl | hp
    · have hs := (P_spec R0 h).1
      refine ⟨?_, by simp⟩
      simp only [encCap]
      rw [if_pos (show R0 ∈ Q ∧ _ from hs)]
      omega
    · obtain ⟨R, hR, hp⟩ := List.mem_flatMap.1 hp
      obtain ⟨g1, g2⟩ := vs_good R0 h R hR
      have := A_ne R p g1 g2 hp
      exact ⟨this.1, this.2.2⟩
  have A_s : ∀ R0 ∈ P, ∀ R ∈ vs R0, ∀ p ∈ A R, p.1 ≠ EncVtx.s := by
    intro R0 h R hR p hp
    obtain ⟨g1, g2⟩ := vs_good R0 h R hR
    exact (A_ne R p g1 g2 hp).2.1
  have B_nodup : (P.toList.flatMap B).Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨?_, ?_⟩
    · intro R0 h
      rw [Finset.mem_toList] at h
      have hs := (P_spec R0 h).1
      obtain ⟨h1, _⟩ := hw R0 hs
      have vnd : (vs R0).Nodup := by
        rw [List.nodup_iff_injective_get]
        intro i j hij
        have a := h1 i.1 i.2
        have b := h1 j.1 j.2
        rw [List.get_eq_getElem, List.get_eq_getElem] at hij
        rw [← hij] at b
        exact Fin.ext (o_disj _ _ _ _ _ hs hs a b).2
      simp only [hB]
      rw [List.nodup_cons]
      refine ⟨fun hm => ?_, ?_⟩
      · obtain ⟨R, hR, hp⟩ := List.mem_flatMap.1 hm
        exact A_s R0 h R hR _ hp rfl
      · rw [List.nodup_flatMap]
        refine ⟨fun R _ => A_nodup R, ?_⟩
        refine List.Pairwise.imp ?_ vnd
        intro a b hab p hp hp'
        exact hab (A_disj a b p hp hp')
    · refine List.Pairwise.imp_of_mem ?_ (Finset.nodup_toList P)
      intro a b ha hb hab p hp hp'
      rw [Finset.mem_toList] at ha hb
      have sa := (P_spec a ha).1
      have sb := (P_spec b hb).1
      simp only [hB] at hp hp'
      rcases List.mem_cons.1 hp with e | hp <;> rcases List.mem_cons.1 hp' with e' | hp'
      · rw [e] at e'
        exact hab (EncVtx.minusRegion.inj (Prod.mk.inj e').2)
      · obtain ⟨R, hR, hpR⟩ := List.mem_flatMap.1 hp'
        exact A_s b hb R hR p hpR (by rw [e])
      · obtain ⟨R, hR, hpR⟩ := List.mem_flatMap.1 hp
        exact A_s a ha R hR p hpR (by rw [e'])
      · obtain ⟨R, hR, hpR⟩ := List.mem_flatMap.1 hp
        obtain ⟨R', hR', hpR'⟩ := List.mem_flatMap.1 hp'
        have := A_disj R R' p hpR hpR'
        subst this
        obtain ⟨i, hi, ei⟩ := List.getElem_of_mem hR
        obtain ⟨j, hj, ej⟩ := List.getElem_of_mem hR'
        have x := (hw a sa).1 i hi
        have y := (hw b sb).1 j hj
        rw [ei] at x
        rw [ej] at y
        exact hab (o_disj _ _ _ _ _ sa sb x y).1
  -- the flow
  set L := P.toList.map path with hL
  have count_split : ∀ (p : EncVtx n × EncVtx n) (l : List (Finset (Fin n))), (∀ x ∈ l, x ∈ P) →
      ((l.map path).flatMap pairs).count p =
        (l.flatMap B).count p + (l.map fun R0 => (tv R0, EncVtx.t)).count p := by
    intro p l
    induction l with
    | nil => simp
    | cons a l ih =>
      intro h
      simp only [List.map_cons, List.flatMap_cons, List.count_append]
      rw [(path_pairs a (h a (by simp))).1, ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]
      simp only [List.count_append, List.count_cons, List.count_nil]
      omega
  have hcap : ∀ a b, (L.flatMap pairs).count (a, b) ≤ encCap G F k θ M Q a b := by
    intro a b
    rw [hL, count_split (a, b) _ (fun x hx => Finset.mem_toList.1 hx)]
    by_cases hb : b = EncVtx.t
    · subst hb
      have z : (P.toList.flatMap B).count (a, EncVtx.t) = 0 := by
        refine List.count_eq_zero.2 (fun h => ?_)
        obtain ⟨R0, h0, hp⟩ := List.mem_flatMap.1 h
        exact (B_spec R0 (Finset.mem_toList.1 h0) _ hp).2 rfl
      rw [z, zero_add]
      have e : (P.toList.map fun R0 => (tv R0, (EncVtx.t : EncVtx n))).count (a, (EncVtx.t : EncVtx n)) =
          (P.filter fun R0 => tv R0 = a).card := by
        rw [List.count_eq_countP, List.countP_map, List.countP_eq_length_filter,
          ← List.toFinset_card_of_nodup ((Finset.nodup_toList P).filter _)]
        congr 1
        ext x
        simp
      rw [e]
      have h1 : (P.filter fun R0 => tv R0 = a).card ≤ (acc (some a)).card := by
        refine Finset.card_le_card_of_injOn en (fun x hx => ?_) (en_inj.mono (fun x hx => ?_))
        · rw [Finset.mem_coe, Finset.mem_filter] at hx
          have := (P_spec x hx.1).2.2
          rw [hx.2] at this
          exact this
        · rw [Finset.mem_coe, Finset.mem_filter, hPdef, Finset.mem_filter] at hx
          exact hx.1.1
      refine h1.trans ?_
      rw [((hacc (some a)).1 a rfl).2]
      exact min_le_right _ _
    · have z : (P.toList.map fun R0 => (tv R0, EncVtx.t)).count (a, b) = 0 := by
        refine List.count_eq_zero.2 (fun h => ?_)
        obtain ⟨R0, _, hp⟩ := List.mem_map.1 h
        exact hb (Prod.mk.inj hp).2.symm
      rw [z, add_zero]
      by_cases hm : (a, b) ∈ P.toList.flatMap B
      · obtain ⟨R0, h0, hp⟩ := List.mem_flatMap.1 hm
        have := (B_spec R0 (Finset.mem_toList.1 h0) _ hp).1
        have h1 := List.nodup_iff_count_le_one.1 B_nodup (a, b)
        simp only at this
        omega
      · rw [List.count_eq_zero.2 hm]
        exact Nat.zero_le _
  obtain ⟨φ, hφ, hval⟩ := flow_of_walks G F k θ M Q L (by
    intro l hl
    obtain ⟨R0, h0, rfl⟩ := List.mem_map.1 hl
    exact (path_pairs R0 (Finset.mem_toList.1 h0)).2) hcap
  have hLlen : L.length = Acc.card := by
    rw [hL, List.length_map, Finset.length_toList, Pcard]
  -- counting
  set U : Finset (Fin n) := Finset.univ.filter fun u => ¬ Covered F M u with hU
  obtain ⟨H, Hadj⟩ : ∃ H : SimpleGraph (Fin n), ∀ a b,
      H.Adj a b ↔ F.Adj a b ∧ ¬ Covered F M a ∧ ¬ Covered F M b :=
    ⟨{ Adj := fun a b => F.Adj a b ∧ ¬ Covered F M a ∧ ¬ Covered F M b
       symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
       loopless := ⟨fun _ h => h.1.ne rfl⟩ }, fun _ _ => Iff.rfl⟩
  have HF : H ≤ F := fun a b h => ((Hadj a b).1 h).1
  have free_nbr : ∀ u, ¬ Covered F M u → ∀ w, F.Adj u w → Covered F M w → w ∈ mr u := by
    intro u hu w huw ⟨μ, hμ, hwμ⟩
    have hun : u ∉ μ.verts F := fun h => hu ⟨μ, hμ, h⟩
    cases μ with
    | normal x y =>
      obtain ⟨h1, h2⟩ := normal_closed hF hM hμ hwμ huw.symm hun
      subst h1 h2
      simpa [hmr] using hμ
    | special r =>
      apply (hun _).elim
      simp [Molecule.verts] at hwμ ⊢
      exact hwμ.trans huw.symm.reachable
  have free_deg : ∀ u, ¬ Covered F M u → deg F u = (mr u).card + deg H u := by
    intro u hu
    unfold deg
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      constructor
      · intro h
        by_cases hw : Covered F M w
        · exact Or.inl (free_nbr u hu w h hw)
        · exact Or.inr ((Hadj _ _).2 ⟨h, hu, hw⟩)
      · rintro (h | h)
        · exact (mr_par u w h).1
        · exact HF h
    · rw [Finset.disjoint_left]
      intro w h1 h2
      rw [Finset.mem_filter, Hadj] at h2
      exact h2.2.2.2 (mr_par u w h1).2.1
  set Lf : Finset (Fin n) := Finset.univ.filter fun v => deg H v = 1 with hLf
  have leaves : ∑ v, (deg H v - 2) ≤ Lf.card := by
    exact forest_leaves H (hF.anti HF)
  have Lf_bound : Lf.card * (θ + 1) ≤ n := by
    set Sa : Fin n → Finset (Fin n) := fun a =>
      insert a (Finset.univ.filter fun w => ∃ x, Molecule.normal x a ∈ M ∧
        w ∈ (Molecule.normal x a).verts F) with hSa
    have memSa : ∀ a w, w ∈ Sa a ↔ w = a ∨ ∃ x, Molecule.normal x a ∈ M ∧
        w ∈ (Molecule.normal x a).verts F := by
      intro a w; simp [hSa]
    have leaf_free : ∀ a ∈ Lf, ¬ Covered F M a ∧ ∃ b, H.Adj a b ∧ ∀ w, H.Adj a w → w = b := by
      intro a ha
      rw [hLf, Finset.mem_filter] at ha
      have h1 := ha.2
      unfold deg at h1
      obtain ⟨b, hb⟩ := Finset.card_eq_one.1 h1
      have hab : H.Adj a b := by
        have : b ∈ ({b} : Finset (Fin n)) := Finset.mem_singleton_self b
        rw [← hb, Finset.mem_filter] at this
        exact this.2
      refine ⟨((Hadj _ _).1 hab).2.1, b, hab, fun w hw => ?_⟩
      have : w ∈ ({b} : Finset (Fin n)) := by
        rw [← hb, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, hw⟩
      exact Finset.mem_singleton.1 this
    refine sum_mul_le Lf Sa (θ + 1) ?_ ?_
    · intro a ha
      obtain ⟨hac, b, hab, huniq⟩ := leaf_free a ha
      have hFab := HF hab
      have hav : a ∈ (Molecule.normal a b).verts F := by simp [Molecule.verts]
      have hnm : Molecule.normal a b ∉ M := fun h => hac ⟨_, h, hav⟩
      have big := hθ.2.2.2.2.2 a b hFab hnm ⟨a, hav, hac⟩
      refine big.trans (Finset.card_le_card (fun w hw => ?_))
      have hw' : (F.deleteEdges {s(a, b)}).Reachable a w := by simpa [Molecule.verts] using hw
      rw [SimpleGraph.reachable_iff_reflTransGen] at hw'
      clear hw
      induction hw' with
      | refl => exact (memSa _ _).2 (Or.inl rfl)
      | @tail c d _ hcd ih =>
        rw [SimpleGraph.deleteEdges_adj] at hcd
        obtain ⟨hcd, hne⟩ := hcd
        rcases (memSa _ _).1 ih with rfl | ⟨x, hx, hcx⟩
        · by_cases hd : Covered F M d
          · have := free_nbr c hac d hcd hd
            simp only [hmr, Finset.mem_filter, Finset.mem_univ, true_and] at this
            exact (memSa _ _).2 (Or.inr ⟨d, this, by simp [Molecule.verts]⟩)
          · have := huniq d ((Hadj _ _).2 ⟨hcd, hac, hd⟩)
            subst this
            exact (hne (by simp)).elim
        · by_cases hd : d ∈ (Molecule.normal x a).verts F
          · exact (memSa _ _).2 (Or.inr ⟨x, hx, hd⟩)
          · exact (memSa _ _).2 (Or.inl (normal_closed hF hM hx hcx hcd hd).2)
    · intro a ha a' ha' hne
      rw [Function.onFun, Finset.disjoint_left]
      intro w h1 h2
      have fa := (leaf_free a ha).1
      have fa' := (leaf_free a' ha').1
      rcases (memSa _ _).1 h1 with h | ⟨x, hx, hwx⟩ <;> rcases (memSa _ _).1 h2 with h' | ⟨x', hx', hwx'⟩
      · exact hne (h.symm.trans h')
      · exact fa ⟨_, hx', h ▸ hwx'⟩
      · exact fa' ⟨_, hx, h' ▸ hwx⟩
      · have := mol_unique hM hx hx' hwx hwx'
        exact hne (Molecule.normal.inj this).2
  -- degrees of covered nodes
  have cov_deg : ∀ u, Covered F M u → deg F u + 1 ≤ 2 * θ := by
    intro u ⟨μ, hμ, hu⟩
    have hupos : 1 ≤ (μ.verts F).card := Finset.card_pos.2 ⟨u, hu⟩
    unfold deg
    cases μ with
    | special r =>
      have h1 : (Finset.univ.filter fun w => F.Adj u w) ⊆ ((Molecule.special r).verts F).erase u := by
        intro w hw
        rw [Finset.mem_filter] at hw
        rw [Finset.mem_erase]
        refine ⟨hw.2.ne.symm, ?_⟩
        simp [Molecule.verts] at hu ⊢
        exact hu.trans hw.2.reachable
      have h2 := Finset.card_le_card h1
      rw [Finset.card_erase_of_mem hu] at h2
      have h3 := hθ.2.2.1 r hμ
      omega
    | normal x y =>
      have h1 : (Finset.univ.filter fun w => F.Adj u w) ⊆
          insert y (((Molecule.normal x y).verts F).erase u) := by
        intro w hw
        rw [Finset.mem_filter] at hw
        rw [Finset.mem_insert, Finset.mem_erase]
        by_cases h : w ∈ (Molecule.normal x y).verts F
        · exact Or.inr ⟨hw.2.ne.symm, h⟩
        · exact Or.inl (normal_closed hF hM hμ hu hw.2 h).2
      have h2 := (Finset.card_le_card h1).trans (Finset.card_insert_le _ _)
      rw [Finset.card_erase_of_mem hu] at h2
      have h3 := hθ.2.2.2.2.1 x y hμ
      omega
  have mol_degsum : ∀ μ ∈ M, ∑ z ∈ μ.verts F, deg F z ≤ 2 * (μ.verts F).card := by
    intro μ hμ
    set V := μ.verts F with hV
    set C : Fin n → Finset (Fin n) := fun z => V.filter fun d => Par F M z d with hC
    have h1 : ∀ z ∈ V, deg F z ≤ (C z).card + 1 := by
      intro z hz
      have hrz := reach_root (hM.1 μ hμ) hz
      set Pz := Finset.univ.filter fun p => F.Adj z p ∧ F.dist p μ.root + 1 = F.dist z μ.root with hPz
      have hP1 : Pz.card ≤ 1 := by
        refine Finset.card_le_one.2 (fun a ha b hb => ?_)
        rw [hPz, Finset.mem_filter] at ha hb
        refine par_unique hF ha.2.1.symm hb.2.1.symm hrz ?_ ?_ <;> omega
      have hsub : (Finset.univ.filter fun w => F.Adj z w) ⊆ C z ∪ Pz := by
        intro w hw
        rw [Finset.mem_filter] at hw
        rw [Finset.mem_union]
        rcases adj_dist hF hw.2 hrz with h | h
        · right
          rw [hPz, Finset.mem_filter]
          exact ⟨Finset.mem_univ _, hw.2, h⟩
        · left
          have hwv := child_mem hF hM hμ hz hw.2 h.symm
          simp only [hC, Finset.mem_filter]
          refine ⟨hwv, hw.2, ⟨μ, hμ, hwv⟩, ?_⟩
          rw [rho_eq hM hμ hwv]; exact h.symm
      have h2 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have : deg F z = (Finset.univ.filter fun w => F.Adj z w).card := by
        unfold deg
        congr
      omega
    have h2 : ∑ z ∈ V, (C z).card ≤ V.card := by
      rw [← Finset.card_biUnion]
      · refine Finset.card_le_card (fun d hd => ?_)
        obtain ⟨z, _, h⟩ := Finset.mem_biUnion.1 hd
        exact (Finset.mem_filter.1 h).1
      · intro a _ b _ hab
        rw [Function.onFun, Finset.disjoint_left]
        intro d h1 h2
        exact hab (par_uniq hF hM (Finset.mem_filter.1 h1).2 (Finset.mem_filter.1 h2).2)
    have := Finset.sum_le_sum h1
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one] at this
    omega
  have En_D : ∀ v, ∀ R ∈ Av v, R ∈ D (yx R) ∧ first R = none ∧ term R = some v := by
    intro v R hR
    simp only [hAv, Finset.mem_filter] at hR
    obtain ⟨h1, h2, h3, _⟩ := term_spec R v hR.2
    exact ⟨(memD _ _).2 ⟨h1, h2, rfl⟩, h3, hR.2⟩
  have ovfl : ∀ v, (∀ u, v = EncVtx.plusNode u → Covered F M u) → (Av v).Nonempty →
      (Av v).card ≤ 2 * encCap G F k θ M Q v EncVtx.t := by
    intro v hv ⟨R1, hR1⟩
    obtain ⟨_, _, ht⟩ := En_D v R1 hR1
    obtain ⟨hR1Q, _, _, h⟩ := term_spec R1 v ht
    rcases h with ⟨e, hs⟩ | ⟨e, hs, hc⟩
    · set u := yx R1 with hu
      have hcov := hv u e
      have h1 : Av v ⊆ D u := by
        intro R hR
        obtain ⟨hD1, _, ht'⟩ := En_D v R hR
        rcases (term_spec R v ht').2.2.2 with ⟨e', _⟩ | ⟨e', _⟩
        · rw [e] at e'
          rw [EncVtx.plusNode.inj e']
          exact hD1
        · rw [e] at e'; cases e'
      have h2 := (Finset.card_le_card h1).trans (hcnt u)
      have h3 := cov_deg u hcov
      have h4 : encCap G F k θ M Q v EncVtx.t = max (k + 1 - deg F u) (2 * θ) := by
        rw [e]
        simp only [encCap, if_pos hs, if_pos hcov]
      omega
    · set Lr := reg (yx R1) with hLr
      have hLQ := (hreg _ hc).1
      have h4 : encCap G F k θ M Q v EncVtx.t = 2 * θ := by
        rw [e]
        simp only [encCap]
        exact if_pos hLQ
      obtain ⟨μ, hμ, hLμ⟩ := hQ.mol Lr hLQ
      set St := Lr.filter fun z => deg F z = k + 1 with hSt
      have h1 : Av v ⊆ St.biUnion D := by
        intro R hR
        obtain ⟨hD1, _, ht'⟩ := En_D v R hR
        rcases (term_spec R v ht').2.2.2 with ⟨e', _⟩ | ⟨e', hs', hc'⟩
        · rw [e] at e'; cases e'
        · rw [e] at e'
          have e'' := EncVtx.plusRegion.inj e'
          rw [Finset.mem_biUnion]
          refine ⟨yx R, ?_, hD1⟩
          rw [hSt, Finset.mem_filter]
          refine ⟨e'' ▸ (hreg _ hc').2, ?_⟩
          have := hfeas (yx R)
          unfold Slack at hs'
          omega
      have h2 : (Av v).card ≤ St.card * (k - 1) := by
        refine (Finset.card_le_card h1).trans (Finset.card_biUnion_le.trans ?_)
        have := Finset.sum_le_sum (s := St) (f := fun z => (D z).card) (g := fun _ => k - 1)
          (fun z _ => hcnt z)
        rwa [Finset.sum_const, smul_eq_mul] at this
      have h3 : St.card * (k + 1) ≤ ∑ z ∈ μ.verts F, deg F z := by
        have a : ∑ z ∈ St, deg F z = St.card * (k + 1) := by
          rw [Finset.sum_congr rfl (fun z hz => (Finset.mem_filter.1 hz).2), Finset.sum_const,
            smul_eq_mul]
        rw [← a]
        exact Finset.sum_le_sum_of_subset ((Finset.filter_subset _ _).trans hLμ)
      have h5 := mol_degsum μ hμ
      have h6 : (μ.verts F).card ≤ 2 * θ := by
        cases hμ' : μ with
        | special r =>
          rw [hμ'] at hμ
          exact hθ.2.2.1 r hμ
        | normal x y =>
          rw [hμ'] at hμ
          exact (hθ.2.2.2.2.1 x y hμ).trans (by omega)
      have h7 : St.card * (k - 1) ≤ St.card * (k + 1) := Nat.mul_le_mul_left _ (by omega)
      omega
  set lost : Fin n → ℕ := fun u =>
    ((D u).filter fun R => first R = none ∧ ¬ Slack k F u).card +
      ((Av (EncVtx.plusNode u)).card - encCap G F k θ M Q (EncVtx.plusNode u) EncVtx.t) with hlost
  have lost_le : ∀ u ∈ U, lost u ≤ deg H u - 2 := by
    intro u hu
    rw [hU, Finset.mem_filter] at hu
    have hfree := hu.2
    have hnj : ¬ Junction F M Q u := fun h => hfree h.1
    have hEu : E u = mr u := by simp only [hE, if_neg hnj, if_pos hfree]
    have h1 := none_count u
    rw [hEu] at h1
    have h2 : (D u).card ≤ k - 1 := hcnt u
    have h3 := free_deg u hfree
    have h4 := hfeas u
    have sub : Av (EncVtx.plusNode u) ⊆ (D u).filter (fun R => first R = none) := by
      intro R hR
      obtain ⟨hD1, hf1, ht'⟩ := En_D _ R hR
      rcases (term_spec R _ ht').2.2.2 with ⟨e', _⟩ | ⟨e', _⟩
      · rw [Finset.mem_filter]
        rw [← EncVtx.plusNode.inj e'] at hD1
        exact ⟨hD1, hf1⟩
      · cases e'
    have h5 := (Finset.card_le_card sub).trans h1
    by_cases hs : Slack k F u
    · have z : ((D u).filter fun R => first R = none ∧ ¬ Slack k F u) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro R _ h
        exact h.2 hs
      have c : encCap G F k θ M Q (EncVtx.plusNode u) EncVtx.t = k + 1 - deg F u := by
        simp only [encCap, if_pos hs, if_neg hfree]
      simp only [hlost, z, Finset.card_empty, c]
      unfold Slack at hs
      omega
    · have z : Av (EncVtx.plusNode u) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro R hR
        obtain ⟨_, _, ht'⟩ := En_D _ R hR
        rcases (term_spec R _ ht').2.2.2 with ⟨e', hs'⟩ | ⟨e', _⟩
        · rw [← EncVtx.plusNode.inj e'] at hs'
          exact hs hs'
        · cases e'
      have h6 : ((D u).filter fun R => first R = none ∧ ¬ Slack k F u).card ≤
          ((D u).filter fun R => first R = none).card := by
        refine Finset.card_le_card (fun R hR => ?_)
        rw [Finset.mem_filter] at hR ⊢
        exact ⟨hR.1, hR.2.1⟩
      simp only [hlost, z, Finset.card_empty]
      unfold Slack at hs
      omega
  have En_card : En.card ≤ 1 + Lf.card + 2 * Acc.card := by
    have h0 : En.card = ∑ ov ∈ T, (En.filter fun R => term R = ov).card :=
      Finset.card_eq_sum_card_fiberwise (fun R hR => Finset.mem_image_of_mem _ hR)
    set Un := U.image (fun u => some (EncVtx.plusNode u)) with hUn
    set bad : Option (EncVtx n) → ℕ := fun ov =>
      match ov with
      | none => (En.filter fun R => term R = none).card
      | some v => 0 with hbad
    set badU : Option (EncVtx n) → ℕ := fun ov =>
      match ov with
      | some v => (Av v).card - encCap G F k θ M Q v EncVtx.t
      | none => 0 with hbadU
    have pt : ∀ ov ∈ T, (En.filter fun R => term R = ov).card ≤
        2 * (acc ov).card + bad ov + (if ov ∈ Un then badU ov else 0) := by
      intro ov hov
      cases ov with
      | none => simp only [hbad]; omega
      | some v =>
        have e : (En.filter fun R => term R = some v) = Av v := rfl
        rw [e, ((hacc (some v)).1 v rfl).2]
        have ne : (Av v).Nonempty := by
          obtain ⟨R, hR, h⟩ := Finset.mem_image.1 hov
          exact ⟨R, Finset.mem_filter.2 ⟨hR, h⟩⟩
        by_cases hm : some v ∈ Un
        · rw [if_pos hm]
          simp only [hbad, hbadU]
          omega
        · rw [if_neg hm]
          have := ovfl v (fun u hu => by
            by_contra h
            exact hm (Finset.mem_image.2 ⟨u, by simpa [hU] using h, by rw [hu]⟩)) ne
          simp only [hbad]
          omega
    have s1 := Finset.sum_le_sum pt
    rw [← h0, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Acc_card] at s1
    have s2 : ∑ ov ∈ T, bad ov ≤ (En.filter fun R => term R = none).card := by
      have : ∀ ov ∈ T, bad ov = if ov = none then (En.filter fun R => term R = none).card else 0 := by
        intro ov _
        cases ov <;> simp [hbad]
      rw [Finset.sum_congr rfl this, Finset.sum_ite_eq']
      split_ifs <;> omega
    have s3 : ∑ ov ∈ T, (if ov ∈ Un then badU ov else 0) ≤
        ∑ u ∈ U, ((Av (EncVtx.plusNode u)).card -
          encCap G F k θ M Q (EncVtx.plusNode u) EncVtx.t) := by
      rw [Finset.sum_ite_mem]
      refine (Finset.sum_le_sum_of_subset (Finset.inter_subset_right)).trans ?_
      rw [hUn, Finset.sum_image]
      intro a _ b _ h
      exact EncVtx.plusNode.inj (Option.some.inj h)
    have s4 : (En.filter fun R => term R = none).card ≤
        1 + ∑ u ∈ U, ((D u).filter fun R => first R = none ∧ ¬ Slack k F u).card := by
      have sub : (En.filter fun R => term R = none) ⊆
          {Rbad} ∪ U.biUnion (fun u => (D u).filter fun R => first R = none ∧ ¬ Slack k F u) := by
        intro R hR
        rw [Finset.mem_filter] at hR
        obtain ⟨hRQ, hn⟩ := En_spec R hR.1
        rw [Finset.mem_union, Finset.mem_singleton, Finset.mem_biUnion]
        by_cases hb : R = Rbad
        · exact Or.inl hb
        · right
          have hf := (nxt_none R).1 hn
          have ht := hR.2
          simp only [hterm] at ht
          rw [if_pos ⟨hRQ, hb, hf⟩] at ht
          split_ifs at ht with h1 h2
          have hnc : ¬ Covered F M (yx R) := fun hc =>
            junc_first R hRQ hb ⟨hc, h2⟩ hf
          refine ⟨yx R, by simpa [hU] using hnc, ?_⟩
          rw [Finset.mem_filter]
          exact ⟨(memD _ _).2 ⟨hRQ, hb, rfl⟩, hf, h1⟩
      have a := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
      rw [Finset.card_singleton] at a
      have b := Finset.card_biUnion_le (s := U)
        (t := fun u => (D u).filter fun R => first R = none ∧ ¬ Slack k F u)
      omega
    have s5 : ∑ u ∈ U, lost u ≤ Lf.card :=
      (Finset.sum_le_sum lost_le).trans
        ((Finset.sum_le_sum_of_subset (Finset.subset_univ U)).trans leaves)
    simp only [hlost, Finset.sum_add_distrib] at s5
    omega
  have sp : (Finset.univ.filter fun r => Molecule.special r ∈ M).card ≤ En.card := by
    have : En.card = S0.card := Finset.card_image_of_injOn en_inj
    rw [this]
    have reg_sp : ∀ r, Molecule.special r ∈ M → reg r ∈ Q ∧ r ∈ reg r := by
      intro r hr
      have hrv : r ∈ (Molecule.special r).verts F := by simp [Molecule.verts]
      exact hreg r (hQ.slack _ hr r hrv (hθ.2.2.2.1 r hr))
    refine Finset.card_le_card_of_injOn reg (fun r hr => ?_) (fun a ha b hb hab => ?_)
    · rw [Finset.mem_coe, Finset.mem_filter] at hr
      have := reg_sp r hr.2
      rw [Finset.mem_coe, memS0]
      exact ⟨this.1, r, hr.2, this.2⟩
    · rw [Finset.mem_coe, Finset.mem_filter] at ha hb
      have h1 := reg_sp a ha.2
      have h2 := reg_sp b hb.2
      rw [← hab] at h2
      obtain ⟨μ, hμ, hsub⟩ := hQ.mol _ h1.1
      have va : a ∈ (Molecule.special a).verts F := by simp [Molecule.verts]
      have vb : b ∈ (Molecule.special b).verts F := by simp [Molecule.verts]
      have e1 := mol_unique hM hμ ha.2 (hsub h1.2) va
      have e2 := mol_unique hM hμ hb.2 (hsub h2.2) vb
      exact Molecule.special.inj (e1.symm.trans e2)
  refine ⟨φ, Acc.card, Lf.card, hφ, by rw [hval, hLlen], Lf_bound, sp.trans En_card⟩

end MinDegST.AddOne.Dev.L169

namespace MinDegST.AddOne

open Dev.L169 in
theorem chk_lemma_16_9 :
    ∃ c : ℝ, 0 < c ∧
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (k : ℕ) (F : SimpleGraph (Fin n))
        (M : Finset (Molecule n)) (𝓡 : Finset (Finset (Fin n))),
        G.Connected → HasSpanningTreeLE G k → IsForestOf G F → Feasible k F →
        2 ≤ numComponents F →
        IsThetaDecomp F k ⌈(10 * n : ℝ) / (numComponents F : ℝ)⌉₊ M →
        IsRegionsOf G F k M 𝓡 →
          ∃ φ : EncVtx n → EncVtx n → ℝ,
            IsEncFlow G F k ⌈(10 * n : ℝ) / (numComponents F : ℝ)⌉₊ M 𝓡 φ ∧
            c * (numComponents F : ℝ) ≤ encFlowValue F k M 𝓡 φ := by
  classical
  refine ⟨1/10, by norm_num, ?_⟩
  intro n G k F M 𝓡 hG hk hF hfeas hf hM h𝓡
  set f := numComponents F with hfdef
  set θ := ⌈(10 * n : ℝ) / (f : ℝ)⌉₊ with hθdef
  have hQ : RegFacts F k M 𝓡 := regFacts hF.2 hM.1 h𝓡
  have hfn : f ≤ n := numComp_le F
  have hn : 2 ≤ n := le_trans hf hfn
  have h10 : 10 * n ≤ θ * f := by
    have h1 : (10 * n : ℝ) / (f : ℝ) ≤ θ := Nat.le_ceil _
    have h2 : (0 : ℝ) < f := by exact_mod_cast (by omega : 0 < f)
    rw [div_le_iff₀ h2] at h1
    exact_mod_cast h1
  have hθ1 : 1 ≤ θ := by
    by_contra h
    have : θ = 0 := by omega
    rw [this, zero_mul] at h10
    omega
  obtain ⟨T, hT, hTk⟩ := hk
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 hn
  have final : ∀ (φ : EncVtx n → EncVtx n → ℝ) (S : ℕ), encFlowValue F k M 𝓡 φ = (S : ℝ) →
      f ≤ 10 * S → (1/10 : ℝ) * (f : ℝ) ≤ encFlowValue F k M 𝓡 φ := by
    intro φ S h1 h2
    have : (f : ℝ) ≤ 10 * (S : ℝ) := by exact_mod_cast h2
    rw [h1]
    linarith
  have nbr : ∀ v : Fin n, ∃ w, T.Adj v w := fun v => hT.2.isConnected.preconnected.exists_adj_of_nontrivial v
  have hk0 : 1 ≤ k := by
    obtain ⟨w, hw⟩ := nbr ⟨0, by omega⟩
    refine le_trans ?_ (hTk ⟨0, by omega⟩)
    exact Finset.card_pos.2 ⟨w, by simpa using hw⟩
  by_cases hk2 : 2 ≤ k
  · have hQne : 𝓡.Nonempty := by
      obtain ⟨r, hr⟩ := exists_special F k M hf hM
      obtain ⟨R, hR, _⟩ := hQ.slack _ hr r (by simp [Molecule.verts]) (hM.2.2.2.1 r hr)
      exact ⟨R, hR⟩
    obtain ⟨Rbad, _, r, x, y, hxy, hch⟩ :=
      tree_exits T hT.2 k hk2 hTk hn 𝓡 hQ.nonempty hQ.disj hQne
    have hcnt : ∀ u, (𝓡.filter fun R => R ≠ Rbad ∧ y R = u).card ≤ k - 1 := by
      intro u
      have hinj : Set.InjOn x (𝓡.filter fun R => R ≠ Rbad ∧ y R = u : Set (Finset (Fin n))) := by
        intro a ha b hb hab
        rw [Finset.mem_coe, Finset.mem_filter] at ha hb
        refine hQ.disj a ha.1 b hb.1 (x a) (hxy a ha.1 ha.2.1).1 ?_
        rw [hab]
        exact (hxy b hb.1 hb.2.1).1
      rw [← Finset.card_image_of_injOn hinj]
      refine hch u _ (fun v hv => ?_)
      obtain ⟨R, hR, rfl⟩ := Finset.mem_image.1 hv
      rw [Finset.mem_filter] at hR
      have := hxy R hR.1 hR.2.1
      rw [hR.2.2] at this
      exact ⟨this.2.2.1.symm, this.2.2.2.symm⟩
    obtain ⟨φ, S, Lv, h1, h2, h3, h4⟩ := main G F k θ M 𝓡 hF.1 hF.2 hfeas hM hθ1 hQ hk2 Rbad x y
      (fun R hR hne => ⟨(hxy R hR hne).1, (hxy R hR hne).2.1, hT.1 (hxy R hR hne).2.2.1⟩) hcnt
    refine ⟨φ, h1, final φ S h2 ?_⟩
    -- many special molecules
    set Sp := Finset.univ.filter (fun r => Molecule.special r ∈ M) with hSp
    set big : Finset F.ConnectedComponent := Finset.univ.filter fun c =>
      2 * θ + 1 ≤ (Finset.univ.filter fun v => F.connectedComponentMk v = c).card with hbig
    have bigb : big.card * (2 * θ + 1) ≤ n := by
      refine sum_mul_le big (fun c => Finset.univ.filter fun v => F.connectedComponentMk v = c)
        (2 * θ + 1) (fun c hc => (Finset.mem_filter.1 hc).2) (fun a _ b _ hab => ?_)
      rw [Function.onFun, Finset.disjoint_left]
      intro v h1 h2
      rw [Finset.mem_filter] at h1 h2
      exact hab (h1.2.symm.trans h2.2)
    have hfc : Fintype.card F.ConnectedComponent = f := by
      rw [hfdef, numComponents, Nat.card_eq_fintype_card]
    have small : f ≤ Sp.card + big.card := by
      have sub : (Finset.univ : Finset F.ConnectedComponent) ⊆
          Sp.image F.connectedComponentMk ∪ big := by
        intro c _
        rw [Finset.mem_union]
        by_cases hc : c ∈ big
        · exact Or.inr hc
        · left
          obtain ⟨v, rfl⟩ := c.exists_rep
          have hcard : ((Molecule.special v).verts F).card ≤ 2 * θ := by
            by_contra h
            apply hc
            refine Finset.mem_filter.2 ⟨Finset.mem_univ _, le_trans (Nat.lt_of_not_le h)
              (Finset.card_le_card (fun w hw => ?_))⟩
            simp [Molecule.verts] at hw ⊢
            exact (SimpleGraph.ConnectedComponent.sound hw).symm
          obtain ⟨r, hr, hvr⟩ := hM.2.1 v hcard
          exact Finset.mem_image.2 ⟨r, by simpa [hSp] using hr,
            (SimpleGraph.ConnectedComponent.sound hvr).symm⟩
      have a := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
      rw [Finset.card_univ, hfc] at a
      have b := Finset.card_image_le (s := Sp) (f := F.connectedComponentMk)
      omega
    have B20 : 20 * big.card ≤ f := by
      have a : 20 * big.card * n ≤ f * n := by
        calc 20 * big.card * n = big.card * (2 * (10 * n)) := by ring
          _ ≤ big.card * (2 * (θ * f)) := Nat.mul_le_mul_left _ (by omega)
          _ = (big.card * (2 * θ)) * f := by ring
          _ ≤ n * f := Nat.mul_le_mul_right _ (le_trans (Nat.mul_le_mul_left _ (by omega)) bigb)
          _ = f * n := by ring
      exact Nat.le_of_mul_le_mul_right a (by omega)
    have L10 : 10 * Lv ≤ f := by
      have a : 10 * Lv * n ≤ f * n := by
        calc 10 * Lv * n = Lv * (10 * n) := by ring
          _ ≤ Lv * (θ * f) := Nat.mul_le_mul_left _ h10
          _ = (Lv * θ) * f := by ring
          _ ≤ n * f := Nat.mul_le_mul_right _ (le_trans (Nat.mul_le_mul_left _ (by omega)) h3)
          _ = f * n := by ring
      exact Nat.le_of_mul_le_mul_right a (by omega)
    omega
  · have hk1 : k = 1 := by omega
    have hn2 : n = 2 := by
      by_contra h
      have h3 : 3 ≤ n := by omega
      have one : ∀ v a b, T.Adj v a → T.Adj v b → a = b := by
        intro v a b ha hb
        have : (Finset.univ.filter fun w => T.Adj v w).card ≤ 1 := by
          refine le_trans (le_of_eq ?_) (hk1 ▸ hTk v)
          unfold deg
          congr
        exact Finset.card_le_one.1 this a (by simpa using ha) b (by simpa using hb)
      set v0 : Fin n := ⟨0, by omega⟩ with hv0
      obtain ⟨w, hw⟩ := nbr v0
      have closed : ∀ z, Relation.ReflTransGen T.Adj v0 z → z = v0 ∨ z = w := by
        intro z hz
        induction hz with
        | refl => exact Or.inl rfl
        | tail _ hbc ih =>
          rcases ih with rfl | rfl
          · exact Or.inr (one _ _ _ hbc hw)
          · exact Or.inl (one _ _ _ hbc hw.symm)
      have all : (Finset.univ : Finset (Fin n)) ⊆ {v0, w} := by
        intro z _
        have := closed z ((SimpleGraph.reachable_iff_reflTransGen _ _).1
          (hT.2.isConnected.preconnected v0 z))
        simpa using this
      have := (Finset.card_le_card all).trans Finset.card_le_two
      rw [Finset.card_univ, Fintype.card_fin] at this
      omega
    subst hn2
    have hf2 : f = 2 := by omega
    have hFa : ¬ F.Adj 0 1 := by
      intro h
      have : Subsingleton F.ConnectedComponent := by
        refine ⟨fun a b => ?_⟩
        obtain ⟨u, rfl⟩ := a.exists_rep
        obtain ⟨v, rfl⟩ := b.exists_rep
        have key : ∀ z : Fin 2, F.Reachable 0 z := by
          intro z
          fin_cases z
          · exact SimpleGraph.Reachable.refl _
          · exact h.reachable
        exact SimpleGraph.ConnectedComponent.sound ((key u).symm.trans (key v))
      have : f ≤ 1 := by
        rw [hfdef, numComponents]
        exact Finite.card_le_one_iff_subsingleton.2 this
      omega
    have hv0 : (Molecule.special (0 : Fin 2)).verts F = {0} := by
      ext z
      simp only [Molecule.verts, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton]
      constructor
      · intro hz
        rw [SimpleGraph.reachable_iff_reflTransGen] at hz
        induction hz with
        | refl => rfl
        | @tail b c _ hbc ih =>
          subst ih
          fin_cases c
          · rfl
          · exact (hFa hbc).elim
      · rintro rfl
        exact SimpleGraph.Reachable.refl _
    have hsp : Molecule.special (0 : Fin 2) ∈ M := by
      obtain ⟨r, hr, h0r⟩ := hM.2.1 0 (by rw [hv0, Finset.card_singleton]; omega)
      have : r ∈ (Molecule.special (0 : Fin 2)).verts F := by simpa [Molecule.verts] using h0r
      rw [hv0, Finset.mem_singleton] at this
      rwa [this] at hr
    have h0v : (0 : Fin 2) ∈ (Molecule.special (0 : Fin 2)).verts F := by simp [hv0]
    obtain ⟨R, hR, h0R⟩ := hQ.slack _ hsp 0 h0v (hM.2.2.2.1 0 hsp)
    have h1R : (1 : Fin 2) ∉ R := by
      intro h1
      obtain ⟨μ, hμ, hsub⟩ := hQ.mol R hR
      have e := mol_unique hM.1 hμ hsp (hsub h0R) h0v
      have := hsub h1
      rw [e, hv0, Finset.mem_singleton] at this
      exact absurd this (by decide)
    have hG01 : G.Adj 0 1 := by
      obtain ⟨w, hw⟩ := nbr 0
      have : w = 1 := by
        have := hw.ne
        omega
      exact hT.1 (this ▸ hw)
    have hslack : Slack k F 1 := by
      unfold Slack deg
      rw [hk1]
      refine Finset.card_le_one.2 (fun a ha b hb => ?_)
      rw [Finset.mem_filter] at ha hb
      have := ha.2.ne
      have := hb.2.ne
      omega
    set path : List (EncVtx 2) :=
      [EncVtx.s, EncVtx.minusRegion R, EncVtx.plusNode 1, EncVtx.t] with hpath
    have a1 : 0 < encCap G F k θ M 𝓡 EncVtx.s (EncVtx.minusRegion R) := by
      simp only [encCap]
      rw [if_pos ⟨hR, 0, hsp, h0R⟩]
      omega
    have a2 : 0 < encCap G F k θ M 𝓡 (EncVtx.minusRegion R) (EncVtx.plusNode 1) := by
      simp only [encCap]
      rw [if_pos ⟨hR, 0, h0R, h1R, hG01, hslack⟩]
      omega
    have a3 : 0 < encCap G F k θ M 𝓡 (EncVtx.plusNode 1) EncVtx.t := by
      simp only [encCap, if_pos hslack]
      unfold Slack at hslack
      split_ifs <;> omega
    obtain ⟨φ, h1, h2⟩ := flow_of_walks G F k θ M 𝓡 [path] (by
      intro l hl
      rw [List.mem_singleton] at hl
      subst hl
      exact ⟨rfl, rfl⟩) (by
      intro a b
      have nd : (pairs path).Nodup := by simp [pairs, hpath]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      by_cases hm : (a, b) ∈ pairs path
      · have c := List.nodup_iff_count_le_one.1 nd (a, b)
        simp only [pairs, hpath, List.tail_cons, List.zip_cons_cons, List.zip_nil_right,
          List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
      · rw [List.count_eq_zero.2 hm]
        exact Nat.zero_le _)
    refine ⟨φ, h1, final φ 1 h2 (by omega)⟩

end MinDegST.AddOne

end

theorem solution : type_of% @MinDegST.AddOne.chk_lemma_16_9 := @MinDegST.AddOne.chk_lemma_16_9
