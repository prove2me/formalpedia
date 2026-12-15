-- Prove2me | solution 1 for DecrNearAddAPSP.W2.lemma_2_4
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T01:18:29.809103+00:00
-- url     : https://prove2.me/submissions/470d11c0-087f-4437-b44d-9713dddce51e

import Mathlib
import Definitions.hex_55.hex_5b.Def_DecrNearAddAPSP_W2_Graphs
import Definitions.hex_a3.hex_a5.Def_DecrNearAddAPSP_W2_MonoES

open DecrNearAddAPSP.W2

namespace L24

variable {β : Type}

lemma least_le {K : DGraph β} {s : β} {τ : ℕ} {L ℓ : β → ℕ∞}
    (h : LevelAdmissible K s τ L ℓ) (v : β) : leastLevels K s τ L v ≤ ℓ v :=
  iInf₂_le ℓ h

lemma le_least {K : DGraph β} {s : β} {τ : ℕ} {L : β → ℕ∞} {v : β} {c : ℕ∞}
    (h : ∀ ℓ, LevelAdmissible K s τ L ℓ → c ≤ ℓ v) : c ≤ leastLevels K s τ L v :=
  le_iInf₂ h

lemma least_attained {K : DGraph β} {s : β} {τ : ℕ} {L : β → ℕ∞}
    (hne : ∃ ℓ, LevelAdmissible K s τ L ℓ) (v : β) :
    ∃ ℓ, LevelAdmissible K s τ L ℓ ∧ ℓ v = leastLevels K s τ L v := by
  have : Nonempty {ℓ // LevelAdmissible K s τ L ℓ} := ⟨⟨hne.choose, hne.choose_spec⟩⟩
  obtain ⟨⟨ℓ, hℓ⟩, he⟩ := ENat.exists_eq_iInf (fun ℓ : {ℓ // LevelAdmissible K s τ L ℓ} => ℓ.1 v)
  refine ⟨ℓ, hℓ, he.trans ?_⟩
  unfold leastLevels
  rw [iInf_subtype']

lemma adm_least {K : DGraph β} {s : β} {τ : ℕ} {L : β → ℕ∞}
    (hne : ∃ ℓ, LevelAdmissible K s τ L ℓ) : LevelAdmissible K s τ L (leastLevels K s τ L) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨ℓ, hℓ, he⟩ := least_attained hne s
    rw [← he]; exact hℓ.1
  · intro v hv
    obtain ⟨ℓ, hℓ, he⟩ := least_attained hne v
    rw [← he]
    refine le_trans (iInf_mono fun x => ?_) (hℓ.2.1 v hv)
    exact add_le_add (least_le hℓ x) le_rfl
  · intro v
    obtain ⟨ℓ, hℓ, he⟩ := least_attained hne v
    rw [← he]; exact hℓ.2.2.1 v
  · intro v
    exact le_least fun ℓ hℓ => hℓ.2.2.2 v

open Classical in
lemma adm_nonempty (K : DGraph β) (s : β) (τ : ℕ) (L : β → ℕ∞) (hL : L s = 0) :
    ∃ ℓ, LevelAdmissible K s τ L ℓ := by
  refine ⟨fun v => if v = s then 0 else ⊤, by simp, ?_, ?_, ?_⟩
  · intro v hv; simp [hv]
  · intro v; by_cases hv : v = s <;> simp [hv]
  · intro v; by_cases hv : v = s
    · subst hv; simp [hL]
    · simp [hv]

lemma adm_mono {K : ℕ → DGraph β} {s : β} {τ : ℕ} (t : ℕ) :
    LevelAdmissible (K t) s τ (if t = 0 then (fun _ => 0) else monoLevels K s τ (t - 1))
      (monoLevels K s τ t) := by
  induction t with
  | zero =>
    simp only [if_true]
    exact adm_least (adm_nonempty _ _ _ _ rfl)
  | succ t ih =>
    simp only [Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel]
    exact adm_least (adm_nonempty _ _ _ _ ih.1)

variable {n : ℕ}

lemma ww_cons (G : WGraph (Fin n)) {u v w : Fin n} (h : G.adj.Adj u v) (p : G.adj.Walk v w) :
    G.walkWeight (SimpleGraph.Walk.cons h p) = G.wt s(u, v) + G.walkWeight p := by
  simp [WGraph.walkWeight]

lemma ww_concat (G : WGraph (Fin n)) {u v w : Fin n} (p : G.adj.Walk u v) (h : G.adj.Adj v w) :
    G.walkWeight (p.concat h) = G.walkWeight p + G.wt s(v, w) := by
  simp [WGraph.walkWeight, SimpleGraph.Walk.edges_concat]

lemma ww_reverse (G : WGraph (Fin n)) {u v : Fin n} (p : G.adj.Walk u v) :
    G.walkWeight p.reverse = G.walkWeight p := by
  simp [WGraph.walkWeight, SimpleGraph.Walk.edges_reverse, List.map_reverse, List.sum_reverse]

lemma dist_le (G : WGraph (Fin n)) {u v : Fin n} (p : G.adj.Walk u v) :
    G.dist u v ≤ G.walkWeight p := iInf_le _ p

lemma dist_self (G : WGraph (Fin n)) (u : Fin n) : G.dist u u = 0 :=
  le_antisymm ((dist_le G SimpleGraph.Walk.nil).trans (by simp [WGraph.walkWeight])) bot_le

lemma exists_opt (G : WGraph (Fin n)) {u v : Fin n} (h : G.dist u v ≠ ⊤) :
    ∃ p : G.adj.Walk u v, (G.walkWeight p : ℕ∞) = G.dist u v := by
  have : Nonempty (G.adj.Walk u v) := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    exact h (by simp [WGraph.dist])
  exact ENat.exists_eq_iInf _

lemma dist_le_add (G : WGraph (Fin n)) {s x v : Fin n} (h : G.adj.Adj x v) :
    G.dist s v ≤ G.dist s x + (G.wt s(x, v) : ℕ∞) := by
  by_cases hx : G.dist s x = ⊤
  · simp [hx]
  obtain ⟨p, hp⟩ := exists_opt G hx
  rw [← hp]
  refine (dist_le G (p.concat h)).trans ?_
  rw [ww_concat]; push_cast; rfl

open Classical in
lemma toD_eq (G : WGraph (Fin n)) (x v : Fin n) :
    G.toD x v = if G.adj.Adj x v then (G.wt s(x, v) : ℕ∞) else ⊤ := rfl

/-- Admissible levels dominate distances. -/
lemma dist_le_of_adm (G : WGraph (Fin n)) (hpos : G.PosWeights) {s : Fin n} {τ : ℕ}
    {L ℓ : Fin n → ℕ∞} (hℓ : LevelAdmissible G.toD s τ L ℓ) (v : Fin n) :
    G.dist s v ≤ ℓ v := by
  suffices H : ∀ k : ℕ, ∀ v, ℓ v = k → G.dist s v ≤ k by
    cases h : ℓ v with
    | top => exact le_top
    | coe k => exact H k v h
  have : Nonempty (Fin n) := ⟨v⟩
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro v hv
    by_cases hvs : v = s
    · subst hvs; rw [dist_self]; exact bot_le
    have hinf := hℓ.2.1 v hvs
    rw [hv] at hinf
    obtain ⟨x, hx⟩ := ENat.exists_eq_iInf (fun x => ℓ x + G.toD x v)
    rw [← hx] at hinf
    rw [toD_eq] at hinf
    by_cases hadj : G.adj.Adj x v
    · rw [if_pos hadj] at hinf
      have hw : 1 ≤ G.wt s(x, v) := hpos _ hadj
      cases hlx : ℓ x with
      | top => rw [hlx] at hinf; simp at hinf
      | coe k' =>
        rw [hlx] at hinf
        have hk : k' + G.wt s(x, v) ≤ k := by exact_mod_cast hinf
        have := ih k' (by omega) x hlx
        refine (dist_le_add G (s := s) hadj).trans ?_
        calc G.dist s x + (G.wt s(x, v) : ℕ∞) ≤ (k' : ℕ∞) + G.wt s(x, v) := by gcongr
          _ ≤ k := by exact_mod_cast hk
    · rw [if_neg hadj] at hinf; simp at hinf

end L24

open L24 in
theorem solution {n : ℕ} (H : ℕ → WGraph (Fin n)) (s : Fin n) (τ : ℕ)
    (hpos : ∀ t, (H t).PosWeights) :
    (∀ v, (H 0).dist s v ≤ (τ : ℕ∞) →
      monoLevels (fun t => (H t).toD) s τ 0 v = (H 0).dist s v) ∧
    (∀ t v, (H t).dist s v ≤ monoLevels (fun t => (H t).toD) s τ t v) ∧
    (∀ t v, monoLevels (fun t => (H t).toD) s τ t v ≤
      monoLevels (fun t => (H t).toD) s τ (t + 1) v) ∧
    (∀ t v, monoLevels (fun t => (H t).toD) s τ t v <
        monoLevels (fun t => (H t).toD) s τ (t + 1) v →
      monoLevels (fun t => (H t).toD) s τ (t + 1) v ≤ (τ : ℕ∞) →
      monoLevels (fun t => (H t).toD) s τ (t + 1) v =
        ⨅ x ∈ (H (t + 1)).adj.neighborSet v,
          (monoLevels (fun t => (H t).toD) s τ (t + 1) x + ((H (t + 1)).wt s(x, v) : ℕ∞))) := by
  set K : ℕ → DGraph (Fin n) := fun t => (H t).toD with hK
  have hadm : ∀ t, LevelAdmissible (K t) s τ
      (if t = 0 then (fun _ => 0) else monoLevels K s τ (t - 1)) (monoLevels K s τ t) :=
    fun t => adm_mono t
  have hdist : ∀ t v, (H t).dist s v ≤ monoLevels K s τ t v :=
    fun t v => dist_le_of_adm (H t) (hpos t) (hadm t) v
  have hmono : ∀ t v, monoLevels K s τ t v ≤ monoLevels K s τ (t + 1) v := by
    intro t v
    have := (hadm (t + 1)).2.2.2 v
    simpa using this
  refine ⟨?_, hdist, hmono, ?_⟩
  · -- part (1)
    intro v hv
    refine le_antisymm ?_ (hdist 0 v)
    classical
    let ℓs : Fin n → ℕ∞ := fun y => if (H 0).dist s y ≤ (τ : ℕ∞) then (H 0).dist s y else ⊤
    have hadm' : LevelAdmissible (K 0) s τ (fun _ => 0) ℓs := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp [ℓs, dist_self]
      · intro y hy
        by_cases hyτ : (H 0).dist s y ≤ (τ : ℕ∞)
        · have hfin : (H 0).dist s y ≠ ⊤ := ne_top_of_le_ne_top (by simp) hyτ
          obtain ⟨p, hp⟩ := exists_opt (H 0) hfin
          cases hq : p.reverse with
          | nil => exact absurd rfl hy
          | @cons _ x _ hadj q =>
            have hpw : (H 0).walkWeight p = (H 0).wt s(y, x) + (H 0).walkWeight q := by
              rw [← ww_reverse, hq, ww_cons]
            have hdx : (H 0).dist s x ≤ (H 0).walkWeight q := by
              have := dist_le (H 0) q.reverse
              rwa [ww_reverse] at this
            have hxτ : (H 0).dist s x ≤ (τ : ℕ∞) := by
              refine le_trans hdx (le_trans ?_ hyτ)
              rw [← hp, hpw]; push_cast; exact le_add_self
            refine iInf_le_of_le x ?_
            simp only [ℓs, if_pos hxτ, if_pos hyτ, hK, toD_eq, if_pos hadj.symm]
            rw [← hp, hpw, Sym2.eq_swap]
            push_cast
            rw [add_comm]
            gcongr
        · simp [ℓs, hyτ]
      · intro y
        by_cases hyτ : (H 0).dist s y ≤ (τ : ℕ∞)
        · left; simp [ℓs, hyτ]
        · right; simp [ℓs, hyτ]
      · intro y; exact bot_le
    have := least_le hadm' v
    simp only [ℓs, if_pos hv] at this
    exact this
  · -- part (4)
    intro t v hlt hle
    set ℓ := monoLevels K s τ (t + 1) with hℓdef
    have hA := hadm (t + 1)
    simp only [Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel] at hA
    have hs0 : ∀ r, monoLevels K s τ r s = 0 := fun r => (hadm r).1
    have hvs : v ≠ s := by
      intro h
      rw [hℓdef, h, hs0, hs0] at hlt
      exact lt_irrefl _ hlt
    have hnb : (⨅ x, ℓ x + K (t + 1) x v) =
        ⨅ x ∈ (H (t + 1)).adj.neighborSet v, (ℓ x + ((H (t + 1)).wt s(x, v) : ℕ∞)) := by
      apply le_antisymm
      · refine le_iInf₂ fun x hx => iInf_le_of_le x ?_
        have hx' : (H (t + 1)).adj.Adj x v := ((SimpleGraph.mem_neighborSet _ _ _).mp hx).symm
        simp [hK, toD_eq, hx']
      · refine le_iInf fun x => ?_
        by_cases hx : (H (t + 1)).adj.Adj x v
        · refine iInf₂_le_of_le x ((SimpleGraph.mem_neighborSet _ _ _).mpr hx.symm) ?_
          simp [hK, toD_eq, hx]
        · simp [hK, toD_eq, hx]
    rw [← hnb]
    set m := ⨅ x, ℓ x + K (t + 1) x v with hm
    refine le_antisymm ?_ (hA.2.1 v hvs)
    by_contra hcon
    push_neg at hcon
    classical
    let ℓ' : Fin n → ℕ∞ := Function.update ℓ v (max m (monoLevels K s τ t v))
    have hmax : max m (monoLevels K s τ t v) < ℓ v := max_lt hcon hlt
    have hle' : ∀ y, ℓ' y ≤ ℓ y := by
      intro y; by_cases hy : y = v
      · subst hy; simp [ℓ', hmax.le]
      · simp [ℓ', hy]
    have hadm' : LevelAdmissible (K (t + 1)) s τ (monoLevels K s τ t) ℓ' := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · show Function.update ℓ v _ s = 0
        rw [Function.update_of_ne (Ne.symm hvs)]; exact hA.1
      · intro y hy
        have hinf : (⨅ x, ℓ' x + K (t + 1) x y) ≤ ⨅ x, ℓ x + K (t + 1) x y :=
          iInf_mono fun x => add_le_add (hle' x) le_rfl
        by_cases hyv : y = v
        · subst hyv
          refine hinf.trans ?_
          simp only [ℓ', Function.update_self]
          exact le_max_left _ _
        · refine hinf.trans ?_
          simp only [ℓ', Function.update_of_ne hyv]
          exact hA.2.1 y hy
      · intro y
        by_cases hyv : y = v
        · subst hyv; left
          simp only [ℓ', Function.update_self]
          exact hmax.le.trans hle
        · simp only [ℓ', Function.update_of_ne hyv]; exact hA.2.2.1 y
      · intro y
        by_cases hyv : y = v
        · subst hyv; simp [ℓ']
        · simp only [ℓ', Function.update_of_ne hyv]; exact hA.2.2.2 y
    have := least_le hadm' v
    simp only [ℓ', Function.update_self] at this
    have h2 : ℓ v ≤ max m (monoLevels K s τ t v) := this
    exact absurd (lt_of_le_of_lt h2 hmax) (lt_irrefl _)
