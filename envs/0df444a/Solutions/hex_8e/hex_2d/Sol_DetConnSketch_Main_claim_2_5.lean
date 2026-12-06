-- Prove2me | solution 1 for DetConnSketch.Main.claim_2_5
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-06T06:05:55.426625+00:00
-- url     : https://prove2.me/submissions/f52a7538-7192-4e27-9fdd-31ec93df6367

import Mathlib
import Definitions.hex_56.hex_71.Def_DetConnSketch_Main_Protocol
import Definitions.hex_4e.hex_18.Def_DetConnSketch_Main_ApexGraph

set_option autoImplicit false

namespace DetConnSketch.Main

namespace C25

variable {n : ℕ}

/-- Bob's deletion: the edges of `GB` on the old vertices and the star edges to `T`. -/
def del (GB : SimpleGraph (Fin n)) (T : Finset (Fin n)) : SimpleGraph (Fin (n + 1)) :=
  SimpleGraph.fromRel fun x y =>
    (∃ a b : Fin n, x = a.castSucc ∧ y = b.castSucc ∧ GB.Adj a b) ∨
      (x = Fin.last n ∧ ∃ w, y = w.castSucc ∧ w ∈ T)

theorem apex_old (G : SimpleGraph (Fin n)) (a b : Fin n) :
    (apexGraph G).Adj a.castSucc b.castSucc ↔ G.Adj a b := by
  unfold apexGraph
  rw [SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨-, (⟨a', b', ha, hb, h⟩ | h) | (⟨a', b', ha, hb, h⟩ | h)⟩
    · rw [Fin.castSucc_inj.1 ha, Fin.castSucc_inj.1 hb]; exact h
    · exact absurd h (Fin.castSucc_ne_last a)
    · rw [Fin.castSucc_inj.1 ha, Fin.castSucc_inj.1 hb]; exact h.symm
    · exact absurd h (Fin.castSucc_ne_last b)
  · intro h
    exact ⟨fun e => G.ne_of_adj h (Fin.castSucc_inj.1 e), Or.inl (Or.inl ⟨a, b, rfl, rfl, h⟩)⟩

theorem apex_star (G : SimpleGraph (Fin n)) (w : Fin n) :
    (apexGraph G).Adj (Fin.last n) w.castSucc := by
  unfold apexGraph
  rw [SimpleGraph.fromRel_adj]
  exact ⟨fun e => Fin.castSucc_ne_last w e.symm, Or.inl (Or.inr rfl)⟩

theorem del_old (GB : SimpleGraph (Fin n)) (T : Finset (Fin n)) (a b : Fin n) :
    (del GB T).Adj a.castSucc b.castSucc ↔ GB.Adj a b := by
  unfold del
  rw [SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨-, (⟨a', b', ha, hb, h⟩ | ⟨h, -⟩) | (⟨a', b', ha, hb, h⟩ | ⟨h, -⟩)⟩
    · rw [Fin.castSucc_inj.1 ha, Fin.castSucc_inj.1 hb]; exact h
    · exact absurd h (Fin.castSucc_ne_last a)
    · rw [Fin.castSucc_inj.1 ha, Fin.castSucc_inj.1 hb]; exact h.symm
    · exact absurd h (Fin.castSucc_ne_last b)
  · intro h
    exact ⟨fun e => GB.ne_of_adj h (Fin.castSucc_inj.1 e), Or.inl (Or.inl ⟨a, b, rfl, rfl, h⟩)⟩

theorem del_star (GB : SimpleGraph (Fin n)) (T : Finset (Fin n)) (w : Fin n) :
    (del GB T).Adj (Fin.last n) w.castSucc ↔ w ∈ T := by
  unfold del
  rw [SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨-, (⟨a', b', ha, -, -⟩ | ⟨-, w', hw, hT⟩) | (⟨a', b', -, hb, -⟩ | ⟨h, -⟩)⟩
    · exact absurd ha.symm (Fin.castSucc_ne_last a')
    · rw [Fin.castSucc_inj.1 hw]; exact hT
    · exact absurd hb.symm (Fin.castSucc_ne_last b')
    · exact absurd h (Fin.castSucc_ne_last w)
  · intro h
    exact ⟨fun e => Fin.castSucc_ne_last w e.symm, Or.inl (Or.inr ⟨rfl, w, rfl, h⟩)⟩

theorem del_le (G GB : SimpleGraph (Fin n)) (hle : GB ≤ G) (T : Finset (Fin n)) :
    del GB T ≤ apexGraph G := by
  intro x y h
  unfold del at h
  rw [SimpleGraph.fromRel_adj] at h
  obtain ⟨hne, (⟨a, b, rfl, rfl, hab⟩ | ⟨rfl, w, rfl, -⟩) | (⟨a, b, rfl, rfl, hab⟩ | ⟨rfl, w, rfl, -⟩)⟩ := h
  · exact (apex_old G a b).2 (hle hab)
  · exact apex_star G w
  · exact ((apex_old G a b).2 (hle hab)).symm
  · exact (apex_star G w).symm

/-- The key characterization of connectivity after Bob's deletion. -/
theorem conn_iff (G GB : SimpleGraph (Fin n)) (T : Finset (Fin n)) :
    (apexGraph G \ del GB T).Connected ↔ ∀ w, ∃ s, s ∉ T ∧ (G \ GB).Reachable w s := by
  set A := apexGraph G \ del GB T
  set K := G \ GB
  have hold : ∀ a b, A.Adj a.castSucc b.castSucc ↔ K.Adj a b := by
    intro a b
    simp only [A, K, SimpleGraph.sdiff_adj, apex_old, del_old]
  have hstar : ∀ w, A.Adj (Fin.last n) w.castSucc ↔ w ∉ T := by
    intro w
    simp only [A, SimpleGraph.sdiff_adj, del_star, apex_star G w, true_and]
  let φ : K →g A := ⟨Fin.castSucc, fun {a b} h => (hold a b).2 h⟩
  constructor
  · intro hA w
    -- invariant along a walk from w.castSucc to last
    have key : ∀ x, Relation.ReflTransGen A.Adj w.castSucc x →
        (∃ s, s ∉ T ∧ K.Reachable w s) ∨ ∃ b, x = b.castSucc ∧ K.Reachable w b := by
      intro x hx
      induction hx with
      | refl => exact Or.inr ⟨w, rfl, SimpleGraph.Reachable.refl _⟩
      | @tail y z _ hyz ih =>
        rcases ih with h | ⟨b, rfl, hb⟩
        · exact Or.inl h
        · refine Fin.lastCases ?_ (fun c => ?_) z hyz
          · intro h
            have := (hstar b).1 h.symm
            exact Or.inl ⟨b, this, hb⟩
          · intro h
            exact Or.inr ⟨c, rfl, hb.trans ((hold b c).1 h).reachable⟩
    have hr := (SimpleGraph.reachable_iff_reflTransGen _ _).1 (hA.preconnected w.castSucc (Fin.last n))
    rcases key _ hr with h | ⟨b, hb, -⟩
    · exact h
    · exact absurd hb.symm (Fin.castSucc_ne_last b)
  · intro h
    have toLast : ∀ x, A.Reachable x (Fin.last n) := by
      intro x
      refine Fin.lastCases (SimpleGraph.Reachable.refl _) (fun w => ?_) x
      obtain ⟨s, hs, hws⟩ := h w
      exact (hws.map φ).trans ((hstar s).2 hs).symm.reachable
    exact ⟨fun x y => (toLast x).trans (toLast y).symm⟩

/-- Bob's decoder. -/
noncomputable def decQ {m : ℕ} (P : ConnProtocol (Fin (n + 1)) m) (msg : Fin m → Bool)
    (GB : SimpleGraph (Fin n)) (u v : Fin n) : Prop :=
  ∃ T : Finset (Fin n), u ∈ T ∧ v ∈ T ∧ P.dec msg (del GB T) = false ∧
    ∀ T' ⊆ T, P.dec msg (del GB T') = false → T' = T

theorem decQ_correct {m : ℕ} (P : ConnProtocol (Fin (n + 1)) m) (G GB : SimpleGraph (Fin n))
    (hle : GB ≤ G) : decQ P (P.msg (apexGraph G)) GB = (G \ GB).Reachable := by
  classical
  set K := G \ GB
  -- f T ↔ T contains a whole component
  have hf : ∀ T, P.dec (P.msg (apexGraph G)) (del GB T) = false ↔
      ∃ w, ∀ s, K.Reachable w s → s ∈ T := by
    intro T
    have hc := P.correct (apexGraph G) (del GB T) (del_le G GB hle T)
    rw [conn_iff] at hc
    constructor
    · intro hfalse
      by_contra hno
      push Not at hno
      have : P.dec (P.msg (apexGraph G)) (del GB T) = true := hc.2 (fun w => by
        obtain ⟨s, h1, h2⟩ := hno w
        exact ⟨s, h2, h1⟩)
      rw [hfalse] at this; exact Bool.false_ne_true this
    · rintro ⟨w, hw⟩
      by_contra htrue
      rw [Bool.not_eq_false] at htrue
      obtain ⟨s, hs, hws⟩ := hc.1 htrue w
      exact hs (hw s hws)
  set comp : Fin n → Finset (Fin n) := fun w => Finset.univ.filter (fun s => K.Reachable w s)
  funext u v
  apply propext
  constructor
  · rintro ⟨T, hu, hv, hT, hmin⟩
    obtain ⟨w, hw⟩ := (hf T).1 hT
    have hsub : comp w ⊆ T := fun s hs => hw s (by simpa [comp] using hs)
    have heq := hmin (comp w) hsub ((hf _).2 ⟨w, fun s hs => by simpa [comp] using hs⟩)
    rw [← heq] at hu hv
    simp only [comp, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
    exact hu.symm.trans hv
  · intro huv
    refine ⟨comp u, by simp [comp], by simpa [comp] using huv,
      (hf _).2 ⟨u, fun s hs => by simpa [comp] using hs⟩, fun T' hT' hf' => ?_⟩
    obtain ⟨w, hw⟩ := (hf T').1 hf'
    have hwu : K.Reachable u w := by
      have := hT' (hw w (SimpleGraph.Reachable.refl _))
      simpa [comp] using this
    apply Finset.Subset.antisymm hT'
    intro s hs
    simp only [comp, Finset.mem_filter, Finset.mem_univ, true_and] at hs
    exact hw s (hwu.symm.trans hs)

end C25

open C25 in
theorem claim_2_5' (n m : ℕ) (P : ConnProtocol (Fin (n + 1)) m) :
    ∃ Q : CompProtocol (Fin n) m, ∀ G : SimpleGraph (Fin n), Q.msg G = P.msg (apexGraph G) :=
  ⟨{ msg := fun G => P.msg (apexGraph G)
     dec := decQ P
     correct := fun GA GB hle => decQ_correct P GA GB hle }, fun _ => rfl⟩

end DetConnSketch.Main

open DetConnSketch.Main in
theorem solution (n m : ℕ) (P : ConnProtocol (Fin (n + 1)) m) :
    ∃ Q : CompProtocol (Fin n) m, ∀ G : SimpleGraph (Fin n), Q.msg G = P.msg (apexGraph G) :=
  claim_2_5' n m P

#print axioms solution
