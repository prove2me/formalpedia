-- Prove2me | solution 1 for DetConnSketch.Main.claim_2_2
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-06T06:05:32.844832+00:00
-- url     : https://prove2.me/submissions/f825a01d-690c-4c39-bc9c-aa6fab2c2915

import Mathlib
import Definitions.hex_56.hex_71.Def_DetConnSketch_Main_Protocol
import Definitions.hex_36.hex_0e.Def_DetConnSketch_Main_UniversalGraph

namespace DetConnSketch.Main

namespace C22

variable {V : Type}

theorem reach_sup (A B X : SimpleGraph V) (h : A.Reachable = B.Reachable) :
    (A ⊔ X).Reachable = (B ⊔ X).Reachable := by
  have one : ∀ A B : SimpleGraph V, A.Reachable = B.Reachable →
      ∀ u v, (A ⊔ X).Reachable u v → (B ⊔ X).Reachable u v := by
    intro A B h u v huv
    rw [SimpleGraph.reachable_iff_reflTransGen] at huv
    induction huv with
    | refl => exact SimpleGraph.Reachable.refl _
    | @tail y z _ hyz ih =>
      refine ih.trans ?_
      rcases (SimpleGraph.sup_adj _ _ _ _).1 hyz with hA | hX
      · have hB : B.Reachable y z := h ▸ hA.reachable
        exact hB.mono le_sup_left
      · exact (SimpleGraph.Adj.reachable (G := B ⊔ X) (Or.inr hX))
  funext u v
  exact propext ⟨one A B h u v, one B A h.symm u v⟩

theorem split (GA H GB : SimpleGraph V) (h1 : GB ≤ GA) (h2 : GB ≤ H) :
    GA \ GB = (GA \ H) ⊔ ((GA ⊓ H) \ GB) := by
  ext x y
  simp only [SimpleGraph.sdiff_adj, SimpleGraph.sup_adj, SimpleGraph.inf_adj]
  constructor
  · rintro ⟨ha, hb⟩
    by_cases hh : H.Adj x y
    · exact Or.inr ⟨⟨ha, hh⟩, hb⟩
    · exact Or.inl ⟨ha, hh⟩
  · rintro (⟨ha, hh⟩ | ⟨⟨ha, -⟩, hb⟩)
    · exact ⟨ha, fun hb => hh (h2 hb)⟩
    · exact ⟨ha, hb⟩

theorem same_reach (GA H GB : SimpleGraph V) (h1 : GB ≤ GA) (h2 : GB ≤ H)
    (hna : ¬ (universalGraph V).Adj GA H) :
    (H \ GB).Reachable = (GA \ GB).Reachable := by
  have hr : (H \ GA).Reachable = (GA \ H).Reachable := by
    by_cases heq : GA = H
    · subst heq; rfl
    · by_contra hne
      exact hna ⟨heq, fun h => hne h.symm⟩
  rw [split GA H GB h1 h2, split H GA GB h2 h1, inf_comm]
  exact reach_sup _ _ _ hr

end C22

open C22 in
theorem claim_2_2' (n : ℕ) :
    (∀ m : ℕ, Nonempty (CompProtocol (Fin n) m) → (universalGraph (Fin n)).Colorable (2 ^ m)) ∧
    (∀ c : ℕ, (universalGraph (Fin n)).Colorable c →
      Nonempty (CompProtocol (Fin n) (Nat.clog 2 c))) := by
  classical
  refine ⟨fun m ⟨Q⟩ => ?_, fun c ⟨χ⟩ => ?_⟩
  · have col : (universalGraph (Fin n)).Coloring (Fin m → Bool) :=
      SimpleGraph.Coloring.mk (fun G => Q.msg G) (by
        intro G H hGH heq
        apply hGH.2
        have h1 := Q.correct G (G ⊓ H) inf_le_left
        have h2 := Q.correct H (G ⊓ H) inf_le_right
        rw [sdiff_inf_self_left] at h1
        rw [sdiff_inf_self_right] at h2
        rw [← h1, ← h2, heq])
    have := col.colorable
    simpa [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using this
  · set m := Nat.clog 2 c
    have hc : c ≤ 2 ^ m := Nat.le_pow_clog (by norm_num) c
    have hcard : Fintype.card (Fin m → Bool) = 2 ^ m := by
      simp [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    let e : (Fin m → Bool) ≃ Fin (2 ^ m) := Fintype.equivFinOfCardEq hcard
    let enc : Fin c → (Fin m → Bool) := fun i => e.symm (Fin.castLE hc i)
    have enc_inj : Function.Injective enc := by
      intro i j h
      exact Fin.castLE_injective hc (e.symm.injective h)
    refine ⟨{ msg := fun G => enc (χ G)
              dec := fun msg GB =>
                if h : ∃ H : SimpleGraph (Fin n), GB ≤ H ∧ enc (χ H) = msg
                then (h.choose \ GB).Reachable else (⊥ : SimpleGraph (Fin n)).Reachable
              correct := ?_ }⟩
    intro GA GB hle
    have hex : ∃ H : SimpleGraph (Fin n), GB ≤ H ∧ enc (χ H) = enc (χ GA) := ⟨GA, hle, rfl⟩
    simp only [dif_pos hex]
    obtain ⟨h1, h2⟩ := hex.choose_spec
    have hcol : χ hex.choose = χ GA := enc_inj h2
    have hna : ¬ (universalGraph (Fin n)).Adj GA hex.choose := by
      intro hadj
      exact χ.valid hadj hcol.symm
    exact same_reach GA hex.choose GB hle h1 hna

end DetConnSketch.Main

open DetConnSketch.Main in
theorem solution (n : ℕ) :
    (∀ m : ℕ, Nonempty (CompProtocol (Fin n) m) → (universalGraph (Fin n)).Colorable (2 ^ m)) ∧
    (∀ c : ℕ, (universalGraph (Fin n)).Colorable c →
      Nonempty (CompProtocol (Fin n) (Nat.clog 2 c))) :=
  claim_2_2' n

#print axioms solution
