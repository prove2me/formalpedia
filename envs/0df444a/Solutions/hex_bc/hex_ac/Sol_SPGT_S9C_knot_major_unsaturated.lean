-- Prove2me | solution 1 for SPGT.S9C.knot_major_unsaturated
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:12:00.217197+00:00
-- url     : https://prove2.me/submissions/fc6e5479-c2e0-44d4-9abd-aaf9fb2fcd78

import Mathlib
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition
import Definitions.hex_b7.hex_a0.Def_StrongPerfectGraph_LineGraph_Appears
import Definitions.hex_a5.hex_3a.Def_StrongPerfectGraph_LineGraph_IsOvershadowed
import Definitions.hex_64.hex_1b.Def_StrongPerfectGraph_DoubleSplit_IsKnot
import Definitions.hex_f0.hex_4a.Def_StrongPerfectGraph_DoubleSplit_KnotOutcomes
import Theorems.hex_05.hex_f5.Thm_SPGT_S58_crst_6_1c
import Theorems.hex_05.hex_62.Thm_SPGT_S58_threeConn_K4_K33
import Theorems.hex_64.hex_5b.Thm_StrongPerfectGraph_DoubleSplit_knot_odd_lengths
import Theorems.hex_a5.hex_2d.Thm_SPGT_S9D_knot_appearance
import Theorems.hex_93.hex_5b.Thm_SPGT_S9D_overshadowed_K4

open StrongPerfectGraph.Main StrongPerfectGraph.DoubleSplit

namespace SPGT.S9D.K3

variable {V : Type*}

theorem ip_rev {G : SimpleGraph V} {P : List V} (h : IsInducedPath G P) :
    IsInducedPath G P.reverse := by
  obtain ⟨hne, hnd, hadj⟩ := h
  refine ⟨by simpa using hne, List.nodup_reverse.mpr hnd, ?_⟩
  intro i j
  have hi := i.2; have hj := j.2
  simp only [List.length_reverse] at hi hj
  simp only [List.get_eq_getElem, List.getElem_reverse]
  have := hadj ⟨P.length - 1 - i, by omega⟩ ⟨P.length - 1 - j, by omega⟩
  simp only [List.get_eq_getElem] at this
  rw [this]; omega

theorem pat_rev {G : SimpleGraph V} {p q : List V} (h : KnotPattern G p q) :
    KnotPattern G p.reverse q.reverse := by
  intro a b x y ha hb hx hy
  rw [List.head?_reverse] at ha hx
  rw [List.getLast?_reverse] at hb hy
  obtain ⟨h1, h2⟩ := h b a y x hb ha hy hx
  refine ⟨fun u hu => ?_, fun w hw => ?_⟩
  · have := h1 u (List.mem_reverse.mp hu); exact ⟨this.2, this.1⟩
  · have := h2 w (List.mem_reverse.mp hw); exact ⟨this.2, this.1⟩

theorem pat_compl {G : SimpleGraph V} {P Q : List V} (h : KnotPattern G P Q)
    (hd : ∀ v ∈ P, v ∉ Q) : KnotPattern Gᶜ Q P.reverse := by
  intro a b x y ha hb hx hy
  rw [List.head?_reverse] at hx
  rw [List.getLast?_reverse] at hy
  obtain ⟨h1, h2⟩ := h y x a b hy hx ha hb
  have hxP : x ∈ P := List.mem_of_getLast? hx
  have hyP : y ∈ P := List.mem_of_mem_head? hy
  have haQ : a ∈ Q := List.mem_of_mem_head? ha
  have hbQ : b ∈ Q := List.mem_of_getLast? hb
  refine ⟨fun u hu => ⟨?_, ?_⟩, fun w hw => ⟨?_, ?_⟩⟩
  · have hux : u ≠ x := fun e => hd x hxP (e ▸ hu)
    rw [SimpleGraph.compl_adj, ← (h2 u hu).2, G.adj_comm]; tauto
  · have huy : u ≠ y := fun e => hd y hyP (e ▸ hu)
    rw [SimpleGraph.compl_adj, ← (h2 u hu).1, G.adj_comm]; tauto
  · rw [List.mem_reverse] at hw
    have haw : a ≠ w := fun e => hd w hw (e ▸ haQ)
    rw [SimpleGraph.compl_adj, ← (h1 w hw).1, G.adj_comm]; tauto
  · rw [List.mem_reverse] at hw
    have hbw : b ≠ w := fun e => hd w hw (e ▸ hbQ)
    rw [SimpleGraph.compl_adj, ← (h1 w hw).2, G.adj_comm]; tauto

theorem knot_compl {G : SimpleGraph V} {P₁ P₂ Q₁ Q₂ : List V} (h : IsKnot G P₁ P₂ Q₁ Q₂) :
    IsKnot Gᶜ Q₁ Q₂ P₁.reverse P₂.reverse := by
  obtain ⟨i1, i2, i3, i4, d1, d2, d3, l1, l2, l3, l4, e1, e2, k1, k2, k3, k4⟩ := h
  refine ⟨i3, i4, by rw [compl_compl]; exact ip_rev i1, by rw [compl_compl]; exact ip_rev i2,
    ?_, ?_, ?_, l3, l4, by simpa using l1, by simpa using l2, ?_, ?_,
    pat_compl k1 (fun v hv => (d1 v hv).2.1), pat_compl k3 (fun v hv => (d2 v hv).1),
    pat_compl k2 (fun v hv => (d1 v hv).2.2), ?_⟩
  · intro v hv
    simp only [List.mem_reverse]
    exact ⟨d3 v hv, fun h => (d1 v h).2.1 hv, fun h => (d2 v h).1 hv⟩
  · intro v hv
    simp only [List.mem_reverse]
    exact ⟨fun h => (d1 v h).2.2 hv, fun h => (d2 v h).2 hv⟩
  · intro v hv
    simp only [List.mem_reverse] at hv ⊢
    exact (d1 v hv).1
  · intro u hu v hv h
    rw [SimpleGraph.compl_adj] at h
    exact h.2 (e2 u hu v hv)
  · intro u hu v hv
    rw [List.mem_reverse] at hu hv
    rw [SimpleGraph.compl_adj]
    exact ⟨fun e => (d1 u hu).1 (e ▸ hv), e1 u hu v hv⟩
  · have := pat_rev (pat_compl k4 (fun v hv => by
      rw [List.mem_reverse]; exact (d2 v hv).2))
    simpa using this


theorem adj_iff {G : SimpleGraph V} {y w : V} (h : y ≠ w) : G.Adj y w ↔ ¬ Gᶜ.Adj y w := by
  rw [SimpleGraph.compl_adj]; tauto

theorem ip_pair {G : SimpleGraph V} {y y' : V} (hne : y ≠ y') (h : G.Adj y y') :
    IsInducedPath G [y, y'] := by
  refine ⟨by simp, by simp [hne], ?_⟩
  intro i j
  have hi := i.2; have hj := j.2
  simp only [List.length_cons, List.length_nil] at hi hj
  rcases i with ⟨_ | _ | i, hi'⟩ <;> rcases j with ⟨_ | _ | j, hj'⟩ <;> simp_all [h.symm]
  all_goals omega

theorem core {G : SimpleGraph V} {a₁ b₁ a₂ b₂ x₁ y₁ x₂ y₂ : V} {C D : List V}
    (hK : IsKnot G [a₁, b₁] [a₂, b₂] C D) (hx1 : C.head? = some x₁) (hy1 : C.getLast? = some y₁)
    (hx2 : D.head? = some x₂) (hy2 : D.getLast? = some y₂)
    {F M : Set V} (hM : knotVerts [a₁, b₁] [a₂, b₂] C D ⊆ M) {y y' : V} (hyF : y ∈ F)
    (hy'F : y' ∈ F) (hne : y ≠ y') (hyy : ¬ Gᶜ.Adj y y') (hyK : y ∉ M) (hy'K : y' ∉ M)
    (h1 : Gᶜ.Adj y b₁) (h2 : Gᶜ.Adj y a₂) (h3 : Gᶜ.Adj y b₂) (h4 : Gᶜ.Adj y y₁) (h5 : Gᶜ.Adj y y₂)
    (hall : ∀ x ∈ M, Gᶜ.Adj y x → x = a₁ ∨ x = b₁ ∨ x = a₂ ∨ x = b₂ ∨ x = y₁ ∨ x = y₂)
    (g1 : Gᶜ.Adj y' a₁) (g2 : Gᶜ.Adj y' a₂) (g3 : Gᶜ.Adj y' b₂) (g4 : Gᶜ.Adj y' x₁)
    (g5 : Gᶜ.Adj y' x₂)
    (gall : ∀ x ∈ M, Gᶜ.Adj y' x → x = a₁ ∨ x = b₁ ∨ x = a₂ ∨ x = b₂ ∨ x = x₁ ∨ x = x₂) :
    KnotOutcome3 G [a₁, b₁] [a₂, b₂] C D F := by
  obtain ⟨i1, i2, i3, i4, d1, d2, d3, l1, l2, l3, l4, e1, e2, k1, k2, k3, k4⟩ := hK
  have p1 := (k1 a₁ b₁ x₁ y₁ rfl rfl hx1 hy1).2
  have p2 := (k2 a₁ b₁ x₂ y₂ rfl rfl hx2 hy2).2
  have hyy' : G.Adj y y' := by
    rw [SimpleGraph.compl_adj] at hyy; by_contra hc; exact hyy ⟨hne, hc⟩
  have mC : ∀ w ∈ C, w ∈ M := fun w hw => hM (Or.inr (Or.inr (Or.inl hw)))
  have mD : ∀ w ∈ D, w ∈ M := fun w hw => hM (Or.inr (Or.inr (Or.inr hw)))
  have mA : ∀ w ∈ [a₁, b₁], w ∈ M := fun w hw => hM (Or.inl hw)
  have mB : ∀ w ∈ [a₂, b₂], w ∈ M := fun w hw => hM (Or.inr (Or.inl hw))
  have nyw : ∀ w ∈ M, y ≠ w := fun w hw e => hyK (e ▸ hw)
  have ny'w : ∀ w ∈ M, y' ≠ w := fun w hw e => hy'K (e ▸ hw)
  have y1D : y₁ ∉ D := fun h => d3 y₁ (List.mem_of_getLast? hy1) h
  have y2C : y₂ ∉ C := fun h => d3 y₂ h (List.mem_of_getLast? hy2)
  have x1D : x₁ ∉ D := fun h => d3 x₁ (List.mem_of_mem_head? hx1) h
  have x2C : x₂ ∉ C := fun h => d3 x₂ h (List.mem_of_mem_head? hx2)
  have nG : ∀ {u w : V}, Gᶜ.Adj u w → ¬ G.Adj u w := fun h => ((SimpleGraph.compl_adj G _ _).mp h).2
  have kC : ∀ w ∈ C, (Gᶜ.Adj y w ↔ w = y₁) := by
    intro w hw
    refine ⟨fun h => ?_, fun h => h ▸ h4⟩
    rcases hall w (mC w hw) h with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [absurd hw (d1 _ (by simp)).2.1, absurd hw (d1 _ (by simp)).2.1,
      absurd hw (d2 _ (by simp)).1, absurd hw (d2 _ (by simp)).1, rfl, absurd hw y2C]
  have kD : ∀ w ∈ D, (Gᶜ.Adj y w ↔ w = y₂) := by
    intro w hw
    refine ⟨fun h => ?_, fun h => h ▸ h5⟩
    rcases hall w (mD w hw) h with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [absurd hw (d1 _ (by simp)).2.2, absurd hw (d1 _ (by simp)).2.2,
      absurd hw (d2 _ (by simp)).2, absurd hw (d2 _ (by simp)).2, absurd hw y1D, rfl]
  have lC : ∀ w ∈ C, (Gᶜ.Adj y' w ↔ w = x₁) := by
    intro w hw
    refine ⟨fun h => ?_, fun h => h ▸ g4⟩
    rcases gall w (mC w hw) h with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [absurd hw (d1 _ (by simp)).2.1, absurd hw (d1 _ (by simp)).2.1,
      absurd hw (d2 _ (by simp)).1, absurd hw (d2 _ (by simp)).1, rfl, absurd hw x2C]
  have lD : ∀ w ∈ D, (Gᶜ.Adj y' w ↔ w = x₂) := by
    intro w hw
    refine ⟨fun h => ?_, fun h => h ▸ g5⟩
    rcases gall w (mD w hw) h with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [absurd hw (d1 _ (by simp)).2.2, absurd hw (d1 _ (by simp)).2.2,
      absurd hw (d2 _ (by simp)).2, absurd hw (d2 _ (by simp)).2, absurd hw x1D, rfl]
  refine ⟨[y, y'], a₁, b₁, y, y', rfl, rfl, ip_pair hne hyy', ⟨0, rfl⟩, ?_, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · intro v hv; simp at hv; rcases hv with rfl | rfl <;> assumption
  · intro w hw
    have hwM : w ∈ M := by rcases hw with h | h | h; exacts [mB w h, mC w h, mD w h]
    rw [adj_iff (nyw w hwM)]
    rcases hw with hw | hw | hw
    · simp at hw
      rcases hw with rfl | rfl
      · simp only [h2, not_true_eq_false, false_iff]; exact e1 a₁ (by simp) _ (by simp)
      · simp only [h3, not_true_eq_false, false_iff]; exact e1 a₁ (by simp) _ (by simp)
    · rw [kC w hw]; have := (p1 w hw).1; tauto
    · rw [kD w hw]; have := (p2 w hw).1; tauto
  · intro w hw
    have hwM : w ∈ M := by rcases hw with h | h | h; exacts [mB w h, mC w h, mD w h]
    rw [adj_iff (ny'w w hwM)]
    rcases hw with hw | hw | hw
    · simp at hw
      rcases hw with rfl | rfl
      · simp only [g2, not_true_eq_false, false_iff]; exact e1 b₁ (by simp) _ (by simp)
      · simp only [g3, not_true_eq_false, false_iff]; exact e1 b₁ (by simp) _ (by simp)
    · rw [lC w hw]; have := (p1 w hw).2; tauto
    · rw [lD w hw]; have := (p2 w hw).2; tauto
  · intro v hv _ _; simp at hv; tauto
  · intro v hv u hu h
    simp at hv hu
    rcases hv with rfl | rfl <;> rcases hu with rfl | rfl
    · exact Or.inl ⟨rfl, rfl⟩
    · exact absurd h (nG h1)
    · exact absurd h (nG g1)
    · exact Or.inr ⟨rfl, rfl⟩


theorem NS_iff {G : SimpleGraph V} {R : Fin 4 → Fin 4 → List V}
    (hR : SPGT.IsAppearance (⊤ : SimpleGraph (Fin 4)) G R) {u v : Fin 4} (huv : u ≠ v) (z : V) :
    z ∈ SPGT.appN (⊤ : SimpleGraph (Fin 4)) R u ∩ SPGT.appS R u v ↔ (R u v).head? = some z := by
  constructor
  · rintro ⟨⟨w, huw, hw⟩, hz⟩
    by_cases hwv : w = v
    · subst hwv; exact hw
    · exfalso
      refine hR.2.1 u w u v huw ((SimpleGraph.top_adj u v).mpr huv) ?_ z (List.mem_of_mem_head? hw) hz
      intro e; rw [Sym2.eq_iff] at e; rcases e with ⟨_, e⟩ | ⟨e, _⟩
      · exact hwv e
      · exact huv e
  · intro h
    exact ⟨⟨v, (SimpleGraph.top_adj u v).mpr huv, h⟩, List.mem_of_mem_head? h⟩

theorem sat_iff {G : SimpleGraph V} {R : Fin 4 → Fin 4 → List V}
    (hR : SPGT.IsAppearance (⊤ : SimpleGraph (Fin 4)) G R) (X : Set V) :
    SPGT.Saturates (⊤ : SimpleGraph (Fin 4)) (SPGT.appS R) (SPGT.appN (⊤ : SimpleGraph (Fin 4)) R) X ↔
      ∀ u, (SPGT.appN (⊤ : SimpleGraph (Fin 4)) R u \ X).Subsingleton := by
  constructor
  · intro hs u y ⟨⟨v, huv, hv⟩, hyX⟩ z ⟨⟨w, huw, hw⟩, hzX⟩
    have hvw : v = w := hs u v w huv huw
      (fun hsub => hyX (hsub ((NS_iff hR huv y).mpr hv)))
      (fun hsub => hzX (hsub ((NS_iff hR huw z).mpr hw)))
    subst hvw
    rw [hv] at hw; exact Option.some.inj hw
  · intro hs u v w huv huw hv hw
    rw [Set.not_subset] at hv hw
    obtain ⟨y, hy, hyX⟩ := hv
    obtain ⟨z, hz, hzX⟩ := hw
    have hy' := (NS_iff hR huv y).mp hy
    have hz' := (NS_iff hR huw z).mp hz
    have hyz : y = z := hs u (Set.mem_sdiff_of_mem hy.1 hyX) (Set.mem_sdiff_of_mem hz.1 hzX)
    subst hyz
    by_contra hvw
    refine hR.2.1 u v u w huv huw ?_ y (List.mem_of_mem_head? hy') (List.mem_of_mem_head? hz')
    intro e; rw [Sym2.eq_iff] at e; rcases e with ⟨_, e⟩ | ⟨e, _⟩
    · exact hvw e
    · exact (SimpleGraph.top_adj u w).mp huw e

theorem sub3 {X : Set V} {a b c : V}
    (h : (a ∈ X ∧ b ∈ X) ∨ (a ∈ X ∧ c ∈ X) ∨ (b ∈ X ∧ c ∈ X)) :
    (({a, b, c} : Set V) \ X).Subsingleton := by
  intro y hy z hz
  simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff] at hy hz
  rcases hy with ⟨rfl | rfl | rfl, h1⟩ <;> rcases hz with ⟨rfl | rfl | rfl, h2⟩ <;> tauto

theorem sub3_conv {X : Set V} {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h : (({a, b, c} : Set V) \ X).Subsingleton) :
    (a ∈ X ∧ b ∈ X) ∨ (a ∈ X ∧ c ∈ X) ∨ (b ∈ X ∧ c ∈ X) := by
  by_cases ha : a ∈ X <;> by_cases hb : b ∈ X <;> by_cases hc : c ∈ X
  all_goals first
    | tauto
    | exact absurd (h (Set.mem_sdiff_of_mem (by simp) ha) (Set.mem_sdiff_of_mem (by simp) hb)) hab
    | exact absurd (h (Set.mem_sdiff_of_mem (by simp) ha) (Set.mem_sdiff_of_mem (by simp) hc)) hac
    | exact absurd (h (Set.mem_sdiff_of_mem (by simp) hb) (Set.mem_sdiff_of_mem (by simp) hc)) hbc


theorem knot_swap {G : SimpleGraph V} {P₁ P₂ Q₁ Q₂ : List V} (h : IsKnot G P₁ P₂ Q₁ Q₂) :
    IsKnot G P₂.reverse P₁ Q₂ Q₁.reverse := by
  obtain ⟨i1, i2, i3, i4, d1, d2, d3, l1, l2, l3, l4, e1, e2, k1, k2, k3, k4⟩ := h
  refine ⟨ip_rev i2, i1, i4, ip_rev i3, ?_, ?_, ?_, by simpa using l2, l1, l4, by simpa using l3,
    ?_, ?_, ?_, pat_rev k3, k2, by simpa using k1⟩
  · intro v hv; rw [List.mem_reverse] at hv; simp only [List.mem_reverse]
    exact ⟨fun h => (d1 v h).1 hv, (d2 v hv).2, (d2 v hv).1⟩
  · intro v hv; simp only [List.mem_reverse]; exact ⟨(d1 v hv).2.2, (d1 v hv).2.1⟩
  · intro v hv; rw [List.mem_reverse]; exact fun h => d3 v h hv
  · intro u hu v hv; rw [List.mem_reverse] at hu; exact fun h => e1 v hv u hu h.symm
  · intro u hu v hv; rw [List.mem_reverse] at hv; exact (e2 v hv u hu).symm
  · simpa using pat_rev k4

theorem memK (a₁ b₁ a₂ b₂ : V) (Q₁ Q₂ : List V) (v : V) :
    v ∈ knotVerts [a₁, b₁] [a₂, b₂] Q₁ Q₂ ↔ v ∈ knotVerts Q₁ Q₂ [b₁, a₁] [b₂, a₂] := by
  simp only [knotVerts, Set.mem_ofPred_eq, List.mem_cons, List.mem_nil_iff, or_false]; tauto

theorem mono3 {X Y : Set V} {a b c : V} (ha : a ∈ X → a ∈ Y) (hb : b ∈ X → b ∈ Y)
    (hc : c ∈ X → c ∈ Y) (h : (a ∈ X ∧ b ∈ X) ∨ (a ∈ X ∧ c ∈ X) ∨ (b ∈ X ∧ c ∈ X)) :
    (a ∈ Y ∧ b ∈ Y) ∨ (a ∈ Y ∧ c ∈ Y) ∨ (b ∈ Y ∧ c ∈ Y) := by tauto

theorem rotL {X : Set V} {a b c : V}
    (h : (a ∈ X ∧ b ∈ X) ∨ (a ∈ X ∧ c ∈ X) ∨ (b ∈ X ∧ c ∈ X)) :
    (b ∈ X ∧ c ∈ X) ∨ (b ∈ X ∧ a ∈ X) ∨ (c ∈ X ∧ a ∈ X) := by tauto

theorem rotR {X : Set V} {a b c : V}
    (h : (a ∈ X ∧ b ∈ X) ∨ (a ∈ X ∧ c ∈ X) ∨ (b ∈ X ∧ c ∈ X)) :
    (c ∈ X ∧ a ∈ X) ∨ (c ∈ X ∧ b ∈ X) ∨ (a ∈ X ∧ b ∈ X) := by tauto

theorem rev3 {X : Set V} {a b c : V}
    (h : (a ∈ X ∧ b ∈ X) ∨ (a ∈ X ∧ c ∈ X) ∨ (b ∈ X ∧ c ∈ X)) :
    (c ∈ X ∧ b ∈ X) ∨ (c ∈ X ∧ a ∈ X) ∨ (b ∈ X ∧ a ∈ X) := by tauto

theorem kv_eq (a₁ b₁ a₂ b₂ : V) (Q₁ Q₂ : List V) :
    knotVerts Q₁ Q₂ [b₁, a₁] [b₂, a₂] = {v | v ∈ Q₁ ++ Q₂ ++ [b₁, a₁] ++ [b₂, a₂]} := by
  ext v; simp only [knotVerts, Set.mem_ofPred_eq, List.mem_append, List.mem_cons, List.mem_nil_iff,
    or_false]; tauto

theorem ncard_list [DecidableEq V] {L : List V} (h : L.Nodup) : {v | v ∈ L}.ncard = L.length := by
  rw [show {v | v ∈ L} = (L.toFinset : Set V) by ext; simp, Set.ncard_coe_finset,
    List.toFinset_card_of_nodup h]

theorem fin4 (u : Fin 4) : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 := by
  revert u; decide

theorem memK2 (a₁ b₁ a₂ b₂ : V) (Q₁ Q₂ : List V) (v : V)
    (h : v ∈ knotVerts [b₂, a₂] [a₁, b₁] Q₂ Q₁.reverse) : v ∈ knotVerts [a₁, b₁] [a₂, b₂] Q₁ Q₂ := by
  simp only [knotVerts, Set.mem_ofPred_eq, List.mem_cons, List.mem_nil_iff, List.mem_reverse,
    or_false] at h ⊢; tauto

theorem head_some {Q : List V} (h : Q ≠ []) : ∃ x, Q.head? = some x := by
  cases Q with | nil => exact absurd rfl h | cons a _ => exact ⟨a, rfl⟩

theorem last_some {Q : List V} (h : Q ≠ []) : ∃ x, Q.getLast? = some x :=
  ⟨Q.getLast h, List.getLast?_eq_some_getLast h⟩

theorem ends_ne {Q : List V} (hnd : Q.Nodup) (hl : 2 ≤ Q.length) {x y : V} (hx : Q.head? = some x)
    (hy : Q.getLast? = some y) : x ≠ y := by
  rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hx
  rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hy
  intro e
  have := (hnd.getElem_inj_iff (i := 0) (j := Q.length - 1) (hi := by omega) (hj := by omega)).mp
    (by rw [Option.some.inj hx, Option.some.inj hy, e])
  omega

theorem K3main {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hG : StrongPerfectGraph.Main.IsBerge G) (P₁ P₂ Q₁ Q₂ : List V) (hK : IsKnot G P₁ P₂ Q₁ Q₂)
    (hEnl : ¬ StrongPerfectGraph.LineGraph.EnlargementAppears (⊤ : SimpleGraph (Fin 4)) G ∧
      ¬ StrongPerfectGraph.LineGraph.EnlargementAppears (⊤ : SimpleGraph (Fin 4)) Gᶜ)
    (hOv : ¬ StrongPerfectGraph.LineGraph.HasOvershadowedAppearance (⊤ : SimpleGraph (Fin 4)) G ∧
      ¬ StrongPerfectGraph.LineGraph.HasOvershadowedAppearance (⊤ : SimpleGraph (Fin 4)) Gᶜ)
    (F : Set V) (hFconn : StrongPerfectGraph.Main.IsConnectedSet G F)
    (hFdisj : Disjoint F (knotVerts P₁ P₂ Q₁ Q₂))
    (hFnl : ¬ IsLocalForKnot G P₁ P₂ Q₁ Q₂ (StrongPerfectGraph.DoubleSplit.attachments G (knotVerts P₁ P₂ Q₁ Q₂) F))
    (hP : P₁.length = 2 ∧ P₂.length = 2) (hQ : ¬ (Q₁.length = 2 ∧ Q₂.length = 2))
    (hmaj : ∀ f ∈ F, (∀ a₁ b₁ a₂ b₂ x₁ y₁ x₂ y₂ : V, P₁.head? = some a₁ → P₁.getLast? = some b₁ →
        P₂.head? = some a₂ → P₂.getLast? = some b₂ → Q₁.head? = some x₁ → Q₁.getLast? = some y₁ →
        Q₂.head? = some x₂ → Q₂.getLast? = some y₂ →
        ((x₁ ∈ {v | v ∈ knotVerts P₁ P₂ Q₁ Q₂ ∧ ¬ G.Adj f v} ∧ b₁ ∈ {v | v ∈ knotVerts P₁ P₂ Q₁ Q₂ ∧ ¬ G.Adj f v}) ∨ (x₁ ∈ {v | v ∈ knotVerts P₁ P₂ Q₁ Q₂ ∧ ¬ G.Adj f v} ∧ b₂ ∈ {v | v ∈ knotVerts P₁ P₂ Q₁ Q₂ ∧ ¬ G.Adj f v}) ∨ (b₁ ∈ {v | v ∈ knotVerts P₁ P₂ Q₁ Q₂ ∧ ¬ G.Adj f v} ∧ b₂ ∈ {v | v ∈ knotVerts P₁ P₂ Q₁ Q₂ ∧ ¬ G.Adj f v})) ∧
        ((y₁ ∈ {v | v ∈ knotVerts P₁ P₂ Q₁ Q₂ ∧ ¬ G.Adj f v} ∧ a₁ ∈ {v | v ∈ knotVerts P₁ P₂ Q₁ Q₂ ∧ ¬ G.Adj f v}) ∨ (y₁ ∈ {v | v ∈ knotVerts P₁ P₂ Q₁ Q₂ ∧ ¬ G.Adj f v} ∧ a₂ ∈ {v | v ∈ knotVerts P₁ P₂ Q₁ Q₂ ∧ ¬ G.Adj f v}) ∨ (a₁ ∈ {v | v ∈ knotVerts P₁ P₂ Q₁ Q₂ ∧ ¬ G.Adj f v} ∧ a₂ ∈ {v | v ∈ knotVerts P₁ P₂ Q₁ Q₂ ∧ ¬ G.Adj f v})) ∧
        ((x₂ ∈ {v | v ∈ knotVerts P₁ P₂ Q₁ Q₂ ∧ ¬ G.Adj f v} ∧ b₁ ∈ {v | v ∈ knotVerts P₁ P₂ Q₁ Q₂ ∧ ¬ G.Adj f v}) ∨ (x₂ ∈ {v | v ∈ knotVerts P₁ P₂ Q₁ Q₂ ∧ ¬ G.Adj f v} ∧ a₂ ∈ {v | v ∈ knotVerts P₁ P₂ Q₁ Q₂ ∧ ¬ G.Adj f v}) ∨ (b₁ ∈ {v | v ∈ knotVerts P₁ P₂ Q₁ Q₂ ∧ ¬ G.Adj f v} ∧ a₂ ∈ {v | v ∈ knotVerts P₁ P₂ Q₁ Q₂ ∧ ¬ G.Adj f v})) ∧
        ((y₂ ∈ {v | v ∈ knotVerts P₁ P₂ Q₁ Q₂ ∧ ¬ G.Adj f v} ∧ a₁ ∈ {v | v ∈ knotVerts P₁ P₂ Q₁ Q₂ ∧ ¬ G.Adj f v}) ∨ (y₂ ∈ {v | v ∈ knotVerts P₁ P₂ Q₁ Q₂ ∧ ¬ G.Adj f v} ∧ b₂ ∈ {v | v ∈ knotVerts P₁ P₂ Q₁ Q₂ ∧ ¬ G.Adj f v}) ∨ (a₁ ∈ {v | v ∈ knotVerts P₁ P₂ Q₁ Q₂ ∧ ¬ G.Adj f v} ∧ b₂ ∈ {v | v ∈ knotVerts P₁ P₂ Q₁ Q₂ ∧ ¬ G.Adj f v}))))
    (hX : ¬ (∀ a₁ b₁ a₂ b₂ x₁ y₁ x₂ y₂ : V, P₁.head? = some a₁ → P₁.getLast? = some b₁ →
        P₂.head? = some a₂ → P₂.getLast? = some b₂ → Q₁.head? = some x₁ → Q₁.getLast? = some y₁ →
        Q₂.head? = some x₂ → Q₂.getLast? = some y₂ →
        ((x₁ ∈ {v | v ∈ knotVerts P₁ P₂ Q₁ Q₂ ∧ ∀ f ∈ F, ¬ G.Adj f v} ∧ b₁ ∈ {v | v ∈ knotVerts P₁ P₂ Q₁ Q₂ ∧ ∀ f ∈ F, ¬ G.Adj f v}) ∨ (x₁ ∈ {v | v ∈ knotVerts P₁ P₂ Q₁ Q₂ ∧ ∀ f ∈ F, ¬ G.Adj f v} ∧ b₂ ∈ {v | v ∈ knotVerts P₁ P₂ Q₁ Q₂ ∧ ∀ f ∈ F, ¬ G.Adj f v}) ∨ (b₁ ∈ {v | v ∈ knotVerts P₁ P₂ Q₁ Q₂ ∧ ∀ f ∈ F, ¬ G.Adj f v} ∧ b₂ ∈ {v | v ∈ knotVerts P₁ P₂ Q₁ Q₂ ∧ ∀ f ∈ F, ¬ G.Adj f v})) ∧
        ((y₁ ∈ {v | v ∈ knotVerts P₁ P₂ Q₁ Q₂ ∧ ∀ f ∈ F, ¬ G.Adj f v} ∧ a₁ ∈ {v | v ∈ knotVerts P₁ P₂ Q₁ Q₂ ∧ ∀ f ∈ F, ¬ G.Adj f v}) ∨ (y₁ ∈ {v | v ∈ knotVerts P₁ P₂ Q₁ Q₂ ∧ ∀ f ∈ F, ¬ G.Adj f v} ∧ a₂ ∈ {v | v ∈ knotVerts P₁ P₂ Q₁ Q₂ ∧ ∀ f ∈ F, ¬ G.Adj f v}) ∨ (a₁ ∈ {v | v ∈ knotVerts P₁ P₂ Q₁ Q₂ ∧ ∀ f ∈ F, ¬ G.Adj f v} ∧ a₂ ∈ {v | v ∈ knotVerts P₁ P₂ Q₁ Q₂ ∧ ∀ f ∈ F, ¬ G.Adj f v})) ∧
        ((x₂ ∈ {v | v ∈ knotVerts P₁ P₂ Q₁ Q₂ ∧ ∀ f ∈ F, ¬ G.Adj f v} ∧ b₁ ∈ {v | v ∈ knotVerts P₁ P₂ Q₁ Q₂ ∧ ∀ f ∈ F, ¬ G.Adj f v}) ∨ (x₂ ∈ {v | v ∈ knotVerts P₁ P₂ Q₁ Q₂ ∧ ∀ f ∈ F, ¬ G.Adj f v} ∧ a₂ ∈ {v | v ∈ knotVerts P₁ P₂ Q₁ Q₂ ∧ ∀ f ∈ F, ¬ G.Adj f v}) ∨ (b₁ ∈ {v | v ∈ knotVerts P₁ P₂ Q₁ Q₂ ∧ ∀ f ∈ F, ¬ G.Adj f v} ∧ a₂ ∈ {v | v ∈ knotVerts P₁ P₂ Q₁ Q₂ ∧ ∀ f ∈ F, ¬ G.Adj f v})) ∧
        ((y₂ ∈ {v | v ∈ knotVerts P₁ P₂ Q₁ Q₂ ∧ ∀ f ∈ F, ¬ G.Adj f v} ∧ a₁ ∈ {v | v ∈ knotVerts P₁ P₂ Q₁ Q₂ ∧ ∀ f ∈ F, ¬ G.Adj f v}) ∨ (y₂ ∈ {v | v ∈ knotVerts P₁ P₂ Q₁ Q₂ ∧ ∀ f ∈ F, ¬ G.Adj f v} ∧ b₂ ∈ {v | v ∈ knotVerts P₁ P₂ Q₁ Q₂ ∧ ∀ f ∈ F, ¬ G.Adj f v}) ∨ (a₁ ∈ {v | v ∈ knotVerts P₁ P₂ Q₁ Q₂ ∧ ∀ f ∈ F, ¬ G.Adj f v} ∧ b₂ ∈ {v | v ∈ knotVerts P₁ P₂ Q₁ Q₂ ∧ ∀ f ∈ F, ¬ G.Adj f v})))) :
    (∃ f ∈ F, ResolvesKnot G P₁ P₂ Q₁ Q₂ {v | v ∈ knotVerts P₁ P₂ Q₁ Q₂ ∧ G.Adj f v}) ∨
    UpToKnotSymmetry (fun A B C D => KnotOutcome2 G A B C D F) P₁ P₂ Q₁ Q₂ ∨
    UpToKnotSymmetry (fun A B C D => KnotOutcome3 G A B C D F) P₁ P₂ Q₁ Q₂ ∨
    UpToKnotSymmetry (fun A B C D => KnotOutcome4 G A B C D F) P₁ P₂ Q₁ Q₂ := by
  classical
  obtain ⟨hP1, hP2⟩ := hP
  obtain ⟨a₁, b₁, rfl⟩ : ∃ a b, P₁ = [a, b] := by
    match P₁, hP1 with
    | [a, b], _ => exact ⟨a, b, rfl⟩
  obtain ⟨a₂, b₂, rfl⟩ : ∃ a b, P₂ = [a, b] := by
    match P₂, hP2 with
    | [a, b], _ => exact ⟨a, b, rfl⟩
  have hK' := hK
  obtain ⟨i1, i2, i3, i4, d1, d2, d3, l1, l2, l3, l4, e1, e2, k1, k2, k3, k4⟩ := hK'
  obtain ⟨x₁, hx1⟩ := head_some i3.1
  obtain ⟨y₁, hy1⟩ := last_some i3.1
  obtain ⟨x₂, hx2⟩ := head_some i4.1
  obtain ⟨y₂, hy2⟩ := last_some i4.1
  have hodd := (knot_odd_lengths G hG _ _ _ _ hK).1
  have he1 : Even Q₁.length := by obtain ⟨k, hk⟩ := hodd.2.2.1; exact ⟨k + 1, by omega⟩
  have he2 : Even Q₂.length := by obtain ⟨k, hk⟩ := hodd.2.2.2; exact ⟨k + 1, by omega⟩
  have hGc : IsBerge Gᶜ := ⟨hG.2, by rw [compl_compl]; exact hG.1⟩
  have hKc : IsKnot Gᶜ Q₁ Q₂ [b₁, a₁] [b₂, a₂] := by simpa using knot_compl hK
  obtain ⟨hApp, -, hVerts, hN⟩ := SPGT.S9D.knot_appearance Gᶜ Q₁ Q₂ b₁ a₁ b₂ a₂ hKc he1 he2
  obtain ⟨N0, N1, N2, N3⟩ := hN x₁ y₁ x₂ y₂ hx1 hy1 hx2 hy2
  have mx1 : x₁ ∈ Q₁ := List.mem_of_mem_head? hx1
  have my1 : y₁ ∈ Q₁ := List.mem_of_getLast? hy1
  have mx2 : x₂ ∈ Q₂ := List.mem_of_mem_head? hx2
  have my2 : y₂ ∈ Q₂ := List.mem_of_getLast? hy2
  have da1 := d1 a₁ (by simp)
  have db1 := d1 b₁ (by simp)
  have da2 := d2 a₂ (by simp)
  have db2 := d2 b₂ (by simp)
  have nab1 : a₁ ≠ b₁ := by have := i1.2.1; simpa using this
  have nab2 : a₂ ≠ b₂ := by have := i2.2.1; simpa using this
  have nxy1 : x₁ ≠ y₁ := ends_ne i3.2.1 l3 hx1 hy1
  have nxy2 : x₂ ≠ y₂ := ends_ne i4.2.1 l4 hx2 hy2
  have hmemK : ∀ v, v ∈ knotVerts [a₁, b₁] [a₂, b₂] Q₁ Q₂ ↔
      v ∈ SPGT.appVerts (⊤ : SimpleGraph (Fin 4)) (SPGT.S9D.knotR Q₁ Q₂ [b₁, a₁] [b₂, a₂]) := by
    intro v; rw [hVerts]; exact memK a₁ b₁ a₂ b₂ Q₁ Q₂ v
  have hFK : ∀ f ∈ F, f ∉ SPGT.appVerts (⊤ : SimpleGraph (Fin 4)) (SPGT.S9D.knotR Q₁ Q₂ [b₁, a₁] [b₂, a₂]) :=
    fun f hf h => Set.disjoint_left.mp hFdisj hf ((hmemK f).mpr h)
  have toK : ∀ v, (v ∈ [a₁, b₁] ∨ v ∈ [a₂, b₂] ∨ v ∈ Q₁ ∨ v ∈ Q₂) →
      v ∈ knotVerts [a₁, b₁] [a₂, b₂] Q₁ Q₂ := fun v h => h
  have Ka1 : a₁ ∈ knotVerts [a₁, b₁] [a₂, b₂] Q₁ Q₂ := toK _ (Or.inl (by simp))
  have Kb1 : b₁ ∈ knotVerts [a₁, b₁] [a₂, b₂] Q₁ Q₂ := toK _ (Or.inl (by simp))
  have Ka2 : a₂ ∈ knotVerts [a₁, b₁] [a₂, b₂] Q₁ Q₂ := toK _ (Or.inr (Or.inl (by simp)))
  have Kb2 : b₂ ∈ knotVerts [a₁, b₁] [a₂, b₂] Q₁ Q₂ := toK _ (Or.inr (Or.inl (by simp)))
  have Kx1 : x₁ ∈ knotVerts [a₁, b₁] [a₂, b₂] Q₁ Q₂ := toK _ (Or.inr (Or.inr (Or.inl mx1)))
  have Ky1 : y₁ ∈ knotVerts [a₁, b₁] [a₂, b₂] Q₁ Q₂ := toK _ (Or.inr (Or.inr (Or.inl my1)))
  have Kx2 : x₂ ∈ knotVerts [a₁, b₁] [a₂, b₂] Q₁ Q₂ := toK _ (Or.inr (Or.inr (Or.inr mx2)))
  have Ky2 : y₂ ∈ knotVerts [a₁, b₁] [a₂, b₂] Q₁ Q₂ := toK _ (Or.inr (Or.inr (Or.inr my2)))
  have n_x1b1 : x₁ ≠ b₁ := fun e => db1.2.1 (e ▸ mx1)
  have n_x1b2 : x₁ ≠ b₂ := fun e => db2.1 (e ▸ mx1)
  have n_b1b2 : b₁ ≠ b₂ := fun e => db1.1 (by rw [e]; simp)
  have n_y1a1 : y₁ ≠ a₁ := fun e => da1.2.1 (e ▸ my1)
  have n_y1a2 : y₁ ≠ a₂ := fun e => da2.1 (e ▸ my1)
  have n_a1a2 : a₁ ≠ a₂ := fun e => da1.1 (by rw [e]; simp)
  have n_b1a2 : b₁ ≠ a₂ := fun e => db1.1 (by rw [e]; simp)
  have n_b1x2 : b₁ ≠ x₂ := fun e => db1.2.2 (e ▸ mx2)
  have n_a2x2 : a₂ ≠ x₂ := fun e => da2.2 (e ▸ mx2)
  have n_b2a1 : b₂ ≠ a₁ := fun e => da1.1 (by rw [← e]; simp)
  have n_b2y2 : b₂ ≠ y₂ := fun e => db2.2 (e ▸ my2)
  have n_a1y2 : a₁ ≠ y₂ := fun e => da1.2.2 (e ▸ my2)
  have hY : IsConnectedSet Gᶜᶜ F := by rw [compl_compl]; exact hFconn
  have hYm : ∀ f ∈ F, SPGT.IsMajor (⊤ : SimpleGraph (Fin 4)) Gᶜ
      (SPGT.appS (SPGT.S9D.knotR Q₁ Q₂ [b₁, a₁] [b₂, a₂]))
      (SPGT.appN (⊤ : SimpleGraph (Fin 4)) (SPGT.S9D.knotR Q₁ Q₂ [b₁, a₁] [b₂, a₂])) f := by
    intro f hf
    refine ⟨fun h => hFK f hf h, (sat_iff hApp _).mpr ?_⟩
    obtain ⟨c0, c1, c2, c3⟩ := hmaj f hf a₁ b₁ a₂ b₂ x₁ y₁ x₂ y₂ rfl rfl rfl rfl hx1 hy1 hx2 hy2
    have tX : ∀ v, v ∈ {v | v ∈ knotVerts [a₁, b₁] [a₂, b₂] Q₁ Q₂ ∧ ¬ G.Adj f v} →
        v ∈ {x | Gᶜ.Adj f x} := by
      intro v ⟨hv, hn⟩
      exact (SimpleGraph.compl_adj G f v).mpr ⟨fun e => hFK f hf ((hmemK f).mp (by rw [e]; exact hv)), hn⟩
    intro u
    rcases (by decide : ∀ u : Fin 4, u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3) u with rfl | rfl | rfl | rfl
    · rw [N0]; exact sub3 (mono3 (tX _) (tX _) (tX _) c0)
    · rw [N1]; exact sub3 (mono3 (tX _) (tX _) (tX _) c1)
    · rw [N2]; exact sub3 (rotL (mono3 (tX _) (tX _) (tX _) c2))
    · rw [N3]; exact sub3 (rev3 (mono3 (tX _) (tX _) (tX _) c3))
  have hXs : ¬ SPGT.Saturates (⊤ : SimpleGraph (Fin 4))
      (SPGT.appS (SPGT.S9D.knotR Q₁ Q₂ [b₁, a₁] [b₂, a₂]))
      (SPGT.appN (⊤ : SimpleGraph (Fin 4)) (SPGT.S9D.knotR Q₁ Q₂ [b₁, a₁] [b₂, a₂]))
      {x | IsCompleteTo Gᶜ x F} := by
    intro hs
    have hs' := (sat_iff hApp _).mp hs
    apply hX
    intro a b c d x y z w ha hb hc hd hx hy hz hw
    simp only [List.head?_cons, Option.some.injEq, List.getLast?_cons_cons,
      List.getLast?_singleton] at ha hb hc hd
    rw [hx1, Option.some.injEq] at hx
    rw [hy1, Option.some.injEq] at hy
    rw [hx2, Option.some.injEq] at hz
    rw [hy2, Option.some.injEq] at hw
    subst ha hb hc hd hx hy hz hw
    have tY : ∀ v, v ∈ knotVerts [a₁, b₁] [a₂, b₂] Q₁ Q₂ → v ∈ {x | IsCompleteTo Gᶜ x F} →
        v ∈ {v | v ∈ knotVerts [a₁, b₁] [a₂, b₂] Q₁ Q₂ ∧ ∀ f ∈ F, ¬ G.Adj f v} := by
      intro v hv hc
      exact ⟨hv, fun f hf h => ((SimpleGraph.compl_adj G v f).mp (hc f hf)).2 h.symm⟩
    have s0 := hs' 0; rw [N0] at s0
    have s1 := hs' 1; rw [N1] at s1
    have s2 := hs' 2; rw [N2] at s2
    have s3 := hs' 3; rw [N3] at s3
    exact ⟨mono3 (tY _ Kx1) (tY _ Kb1) (tY _ Kb2) (sub3_conv n_x1b1 n_x1b2 n_b1b2 s0),
      mono3 (tY _ Ky1) (tY _ Ka1) (tY _ Ka2) (sub3_conv n_y1a1 n_y1a2 n_a1a2 s1),
      rotR (mono3 (tY _ Kb1) (tY _ Ka2) (tY _ Kx2) (sub3_conv n_b1a2 n_b1x2 n_a2x2 s2)),
      rev3 (mono3 (tY _ Kb2) (tY _ Ka1) (tY _ Ky2) (sub3_conv n_b2a1 n_b2y2 n_a1y2 s3))⟩
  have h61 := SPGT.S58.crst_6_1c Gᶜ hGc (⊤ : SimpleGraph (Fin 4)) SPGT.S58.threeConn_K4_K33.1
    (SPGT.S9D.knotR Q₁ Q₂ [b₁, a₁] [b₂, a₂]) hApp F hY hYm hXs
  rcases h61 with ⟨-, R', hR', hO⟩ | ⟨-, -, R', hR', hO⟩ | ⟨hK33, -⟩ | ⟨-, hcard⟩ | h5
  · exact absurd (SPGT.S9D.overshadowed_K4 Gᶜ R' hR' hO) hOv.2
  · rw [compl_compl] at hR' hO
    exact absurd (SPGT.S9D.overshadowed_K4 G R' hR' hO) hOv.1
  · obtain ⟨e⟩ := hK33
    have := Fintype.card_congr e.toEquiv
    simp at this
  · exfalso
    rw [hVerts, kv_eq, ncard_list] at hcard
    · simp only [List.length_append, List.length_cons, List.length_nil] at hcard
      exact hQ ⟨by omega, by omega⟩
    · refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨i3.2.1, i4.2.1,
        fun a ha b hb e => d3 a ha (e ▸ hb)⟩, by simp [nab1.symm], ?_⟩, by simp [nab2.symm], ?_⟩
      · intro a ha b hb e
        rw [List.mem_append] at ha
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hb
        rcases hb with rfl | rfl <;> rcases ha with h | h
        exacts [db1.2.1 (e ▸ h), db1.2.2 (e ▸ h), da1.2.1 (e ▸ h), da1.2.2 (e ▸ h)]
      · intro a ha b hb e
        simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at ha hb
        rcases hb with rfl | rfl <;> rcases ha with (h | h) | h | h
        exacts [db2.1 (e ▸ h), db2.2 (e ▸ h), n_b1b2 (h ▸ e), n_b2a1.symm (h ▸ e),
          da2.1 (e ▸ h), da2.2 (e ▸ h), n_b1a2 (h ▸ e), n_a1a2 (h ▸ e)]
  · rcases h5 with ⟨-, -, w₁, w₂, w₃, w₄, n12, n13, n14, n23, n24, n34, ea, eb, ec, ed, p, q, r, s,
      r12, r23, r34, r41, hp, hq, hr, hs, y, hyF, y', hy'F, hne, hyy, ha1, ha2, ha3, ha4, ha5, hall,
      hb1, hb2, hb3, hb4, hb5, hall'⟩
    have hM1 : knotVerts [a₁, b₁] [a₂, b₂] Q₁ Q₂ ⊆
        SPGT.appVerts (⊤ : SimpleGraph (Fin 4)) (SPGT.S9D.knotR Q₁ Q₂ [b₁, a₁] [b₂, a₂]) :=
      fun v hv => (hmemK v).mp hv
    have hM2 : knotVerts [b₂, a₂] [a₁, b₁] Q₂ Q₁.reverse ⊆
        SPGT.appVerts (⊤ : SimpleGraph (Fin 4)) (SPGT.S9D.knotR Q₁ Q₂ [b₁, a₁] [b₂, a₂]) :=
      fun v hv => (hmemK v).mp (memK2 a₁ b₁ a₂ b₂ Q₁ Q₂ v hv)
    have hKs : IsKnot G [b₂, a₂] [a₁, b₁] Q₂ Q₁.reverse := by simpa using knot_swap hK
    have hy1r : Q₁.reverse.head? = some y₁ := by rw [List.head?_reverse]; exact hy1
    have hx1r : Q₁.reverse.getLast? = some x₁ := by rw [List.getLast?_reverse]; exact hx1
    have hyK := hFK y hyF
    have hy'K := hFK y' hy'F
    have l1' : 2 ≤ Q₁.reverse.length := by simpa using l3
    clear hmaj hX hYm hXs hFnl hmemK
    have up_id : KnotOutcome3 G [a₁, b₁] [a₂, b₂] Q₁ Q₂ F →
        (∃ f ∈ F, ResolvesKnot G [a₁, b₁] [a₂, b₂] Q₁ Q₂
          {v | v ∈ knotVerts [a₁, b₁] [a₂, b₂] Q₁ Q₂ ∧ G.Adj f v}) ∨
        UpToKnotSymmetry (fun A B C D => KnotOutcome2 G A B C D F) [a₁, b₁] [a₂, b₂] Q₁ Q₂ ∨
        UpToKnotSymmetry (fun A B C D => KnotOutcome3 G A B C D F) [a₁, b₁] [a₂, b₂] Q₁ Q₂ ∨
        UpToKnotSymmetry (fun A B C D => KnotOutcome4 G A B C D F) [a₁, b₁] [a₂, b₂] Q₁ Q₂ :=
      fun h => Or.inr (Or.inr (Or.inl (Or.inl h)))
    have up_sw : KnotOutcome3 G [b₂, a₂] [a₁, b₁] Q₂ Q₁.reverse F →
        (∃ f ∈ F, ResolvesKnot G [a₁, b₁] [a₂, b₂] Q₁ Q₂
          {v | v ∈ knotVerts [a₁, b₁] [a₂, b₂] Q₁ Q₂ ∧ G.Adj f v}) ∨
        UpToKnotSymmetry (fun A B C D => KnotOutcome2 G A B C D F) [a₁, b₁] [a₂, b₂] Q₁ Q₂ ∨
        UpToKnotSymmetry (fun A B C D => KnotOutcome3 G A B C D F) [a₁, b₁] [a₂, b₂] Q₁ Q₂ ∨
        UpToKnotSymmetry (fun A B C D => KnotOutcome4 G A B C D F) [a₁, b₁] [a₂, b₂] Q₁ Q₂ :=
      fun h => Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inl h)))))
    have hyy' : ¬ Gᶜ.Adj y' y := fun h => hyy h.symm
    rcases fin4 w₁ with rfl | rfl | rfl | rfl <;> rcases fin4 w₂ with rfl | rfl | rfl | rfl <;>
      rcases fin4 w₃ with rfl | rfl | rfl | rfl <;> rcases fin4 w₄ with rfl | rfl | rfl | rfl
    all_goals (try (exfalso; revert n12 n13 n14 n23 n24 n34; decide))
    all_goals (simp [SPGT.S9D.knotR] at r12 r23 r34 r41 hp hq hr hs)
    have l2' : 2 ≤ Q₂.reverse.length := by simpa using l4
    all_goals (try (exfalso; first
      | (rw [r12] at l3; simp at l3)
      | (rw [r12] at l4; simp at l4)
      | (rw [r12] at l1'; simp at l1')
      | (rw [r23] at l3; simp at l3)
      | (rw [r23] at l4; simp at l4)
      | (rw [r23] at l1'; simp at l1')
      | (rw [r34] at l3; simp at l3)
      | (rw [r34] at l4; simp at l4)
      | (rw [r34] at l1'; simp at l1')
      | (rw [r41] at l3; simp at l3)
      | (rw [r41] at l4; simp at l4)
      | (rw [r41] at l1'; simp at l1')
      | (rw [r12] at l2'; simp at l2')
      | (rw [r23] at l2'; simp at l2')
      | (rw [r34] at l2'; simp at l2')
      | (rw [r41] at l2'; simp at l2')))
    all_goals (try (simp only [hx1, hy1, hx2, hy2, Option.some.injEq] at hp hq hr hs))
    all_goals (subst r12 r23 r34 r41 hp hq hr hs)
    all_goals first
      | exact up_id (core hK hx1 hy1 hx2 hy2 hM1 hyF hy'F hne hyy hyK hy'K ‹_› ‹_› ‹_› ‹_› ‹_› (fun x hx h => by rcases hall x hx h with h | h | h | h | h | h <;> subst h <;> simp) ‹_› ‹_› ‹_› ‹_› ‹_› (fun x hx h => by rcases hall' x hx h with h | h | h | h | h | h <;> subst h <;> simp))
      | exact up_id (core hK hx1 hy1 hx2 hy2 hM1 hy'F hyF hne.symm hyy' hy'K hyK ‹_› ‹_› ‹_› ‹_› ‹_› (fun x hx h => by rcases hall' x hx h with h | h | h | h | h | h <;> subst h <;> simp) ‹_› ‹_› ‹_› ‹_› ‹_› (fun x hx h => by rcases hall x hx h with h | h | h | h | h | h <;> subst h <;> simp))
      | exact up_sw (core hKs hx2 hy2 hy1r hx1r hM2 hyF hy'F hne hyy hyK hy'K ‹_› ‹_› ‹_› ‹_› ‹_› (fun x hx h => by rcases hall x hx h with h | h | h | h | h | h <;> subst h <;> simp) ‹_› ‹_› ‹_› ‹_› ‹_› (fun x hx h => by rcases hall' x hx h with h | h | h | h | h | h <;> subst h <;> simp))
      | exact up_sw (core hKs hx2 hy2 hy1r hx1r hM2 hy'F hyF hne.symm hyy' hy'K hyK ‹_› ‹_› ‹_› ‹_› ‹_› (fun x hx h => by rcases hall' x hx h with h | h | h | h | h | h <;> subst h <;> simp) ‹_› ‹_› ‹_› ‹_› ‹_› (fun x hx h => by rcases hall x hx h with h | h | h | h | h | h <;> subst h <;> simp))

end SPGT.S9D.K3

theorem solution {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hG : StrongPerfectGraph.Main.IsBerge G) (P₁ P₂ Q₁ Q₂ : List V) (hK : IsKnot G P₁ P₂ Q₁ Q₂)
    (hEnl : ¬ StrongPerfectGraph.LineGraph.EnlargementAppears (⊤ : SimpleGraph (Fin 4)) G ∧
      ¬ StrongPerfectGraph.LineGraph.EnlargementAppears (⊤ : SimpleGraph (Fin 4)) Gᶜ)
    (hOv : ¬ StrongPerfectGraph.LineGraph.HasOvershadowedAppearance (⊤ : SimpleGraph (Fin 4)) G ∧
      ¬ StrongPerfectGraph.LineGraph.HasOvershadowedAppearance (⊤ : SimpleGraph (Fin 4)) Gᶜ)
    (F : Set V) (hFconn : StrongPerfectGraph.Main.IsConnectedSet G F)
    (hFdisj : Disjoint F (knotVerts P₁ P₂ Q₁ Q₂))
    (hFnl : ¬ IsLocalForKnot G P₁ P₂ Q₁ Q₂ (attachments G (knotVerts P₁ P₂ Q₁ Q₂) F))
    (hP : P₁.length = 2 ∧ P₂.length = 2) (hQ : ¬ (Q₁.length = 2 ∧ Q₂.length = 2))
    (hmaj : ∀ f ∈ F, (∀ a₁ b₁ a₂ b₂ x₁ y₁ x₂ y₂ : V, P₁.head? = some a₁ → P₁.getLast? = some b₁ →
        P₂.head? = some a₂ → P₂.getLast? = some b₂ → Q₁.head? = some x₁ → Q₁.getLast? = some y₁ →
        Q₂.head? = some x₂ → Q₂.getLast? = some y₂ →
        ((x₁ ∈ {v | v ∈ knotVerts P₁ P₂ Q₁ Q₂ ∧ ¬ G.Adj f v} ∧ b₁ ∈ {v | v ∈ knotVerts P₁ P₂ Q₁ Q₂ ∧ ¬ G.Adj f v}) ∨ (x₁ ∈ {v | v ∈ knotVerts P₁ P₂ Q₁ Q₂ ∧ ¬ G.Adj f v} ∧ b₂ ∈ {v | v ∈ knotVerts P₁ P₂ Q₁ Q₂ ∧ ¬ G.Adj f v}) ∨ (b₁ ∈ {v | v ∈ knotVerts P₁ P₂ Q₁ Q₂ ∧ ¬ G.Adj f v} ∧ b₂ ∈ {v | v ∈ knotVerts P₁ P₂ Q₁ Q₂ ∧ ¬ G.Adj f v})) ∧
        ((y₁ ∈ {v | v ∈ knotVerts P₁ P₂ Q₁ Q₂ ∧ ¬ G.Adj f v} ∧ a₁ ∈ {v | v ∈ knotVerts P₁ P₂ Q₁ Q₂ ∧ ¬ G.Adj f v}) ∨ (y₁ ∈ {v | v ∈ knotVerts P₁ P₂ Q₁ Q₂ ∧ ¬ G.Adj f v} ∧ a₂ ∈ {v | v ∈ knotVerts P₁ P₂ Q₁ Q₂ ∧ ¬ G.Adj f v}) ∨ (a₁ ∈ {v | v ∈ knotVerts P₁ P₂ Q₁ Q₂ ∧ ¬ G.Adj f v} ∧ a₂ ∈ {v | v ∈ knotVerts P₁ P₂ Q₁ Q₂ ∧ ¬ G.Adj f v})) ∧
        ((x₂ ∈ {v | v ∈ knotVerts P₁ P₂ Q₁ Q₂ ∧ ¬ G.Adj f v} ∧ b₁ ∈ {v | v ∈ knotVerts P₁ P₂ Q₁ Q₂ ∧ ¬ G.Adj f v}) ∨ (x₂ ∈ {v | v ∈ knotVerts P₁ P₂ Q₁ Q₂ ∧ ¬ G.Adj f v} ∧ a₂ ∈ {v | v ∈ knotVerts P₁ P₂ Q₁ Q₂ ∧ ¬ G.Adj f v}) ∨ (b₁ ∈ {v | v ∈ knotVerts P₁ P₂ Q₁ Q₂ ∧ ¬ G.Adj f v} ∧ a₂ ∈ {v | v ∈ knotVerts P₁ P₂ Q₁ Q₂ ∧ ¬ G.Adj f v})) ∧
        ((y₂ ∈ {v | v ∈ knotVerts P₁ P₂ Q₁ Q₂ ∧ ¬ G.Adj f v} ∧ a₁ ∈ {v | v ∈ knotVerts P₁ P₂ Q₁ Q₂ ∧ ¬ G.Adj f v}) ∨ (y₂ ∈ {v | v ∈ knotVerts P₁ P₂ Q₁ Q₂ ∧ ¬ G.Adj f v} ∧ b₂ ∈ {v | v ∈ knotVerts P₁ P₂ Q₁ Q₂ ∧ ¬ G.Adj f v}) ∨ (a₁ ∈ {v | v ∈ knotVerts P₁ P₂ Q₁ Q₂ ∧ ¬ G.Adj f v} ∧ b₂ ∈ {v | v ∈ knotVerts P₁ P₂ Q₁ Q₂ ∧ ¬ G.Adj f v}))))
    (hX : ¬ (∀ a₁ b₁ a₂ b₂ x₁ y₁ x₂ y₂ : V, P₁.head? = some a₁ → P₁.getLast? = some b₁ →
        P₂.head? = some a₂ → P₂.getLast? = some b₂ → Q₁.head? = some x₁ → Q₁.getLast? = some y₁ →
        Q₂.head? = some x₂ → Q₂.getLast? = some y₂ →
        ((x₁ ∈ {v | v ∈ knotVerts P₁ P₂ Q₁ Q₂ ∧ ∀ f ∈ F, ¬ G.Adj f v} ∧ b₁ ∈ {v | v ∈ knotVerts P₁ P₂ Q₁ Q₂ ∧ ∀ f ∈ F, ¬ G.Adj f v}) ∨ (x₁ ∈ {v | v ∈ knotVerts P₁ P₂ Q₁ Q₂ ∧ ∀ f ∈ F, ¬ G.Adj f v} ∧ b₂ ∈ {v | v ∈ knotVerts P₁ P₂ Q₁ Q₂ ∧ ∀ f ∈ F, ¬ G.Adj f v}) ∨ (b₁ ∈ {v | v ∈ knotVerts P₁ P₂ Q₁ Q₂ ∧ ∀ f ∈ F, ¬ G.Adj f v} ∧ b₂ ∈ {v | v ∈ knotVerts P₁ P₂ Q₁ Q₂ ∧ ∀ f ∈ F, ¬ G.Adj f v})) ∧
        ((y₁ ∈ {v | v ∈ knotVerts P₁ P₂ Q₁ Q₂ ∧ ∀ f ∈ F, ¬ G.Adj f v} ∧ a₁ ∈ {v | v ∈ knotVerts P₁ P₂ Q₁ Q₂ ∧ ∀ f ∈ F, ¬ G.Adj f v}) ∨ (y₁ ∈ {v | v ∈ knotVerts P₁ P₂ Q₁ Q₂ ∧ ∀ f ∈ F, ¬ G.Adj f v} ∧ a₂ ∈ {v | v ∈ knotVerts P₁ P₂ Q₁ Q₂ ∧ ∀ f ∈ F, ¬ G.Adj f v}) ∨ (a₁ ∈ {v | v ∈ knotVerts P₁ P₂ Q₁ Q₂ ∧ ∀ f ∈ F, ¬ G.Adj f v} ∧ a₂ ∈ {v | v ∈ knotVerts P₁ P₂ Q₁ Q₂ ∧ ∀ f ∈ F, ¬ G.Adj f v})) ∧
        ((x₂ ∈ {v | v ∈ knotVerts P₁ P₂ Q₁ Q₂ ∧ ∀ f ∈ F, ¬ G.Adj f v} ∧ b₁ ∈ {v | v ∈ knotVerts P₁ P₂ Q₁ Q₂ ∧ ∀ f ∈ F, ¬ G.Adj f v}) ∨ (x₂ ∈ {v | v ∈ knotVerts P₁ P₂ Q₁ Q₂ ∧ ∀ f ∈ F, ¬ G.Adj f v} ∧ a₂ ∈ {v | v ∈ knotVerts P₁ P₂ Q₁ Q₂ ∧ ∀ f ∈ F, ¬ G.Adj f v}) ∨ (b₁ ∈ {v | v ∈ knotVerts P₁ P₂ Q₁ Q₂ ∧ ∀ f ∈ F, ¬ G.Adj f v} ∧ a₂ ∈ {v | v ∈ knotVerts P₁ P₂ Q₁ Q₂ ∧ ∀ f ∈ F, ¬ G.Adj f v})) ∧
        ((y₂ ∈ {v | v ∈ knotVerts P₁ P₂ Q₁ Q₂ ∧ ∀ f ∈ F, ¬ G.Adj f v} ∧ a₁ ∈ {v | v ∈ knotVerts P₁ P₂ Q₁ Q₂ ∧ ∀ f ∈ F, ¬ G.Adj f v}) ∨ (y₂ ∈ {v | v ∈ knotVerts P₁ P₂ Q₁ Q₂ ∧ ∀ f ∈ F, ¬ G.Adj f v} ∧ b₂ ∈ {v | v ∈ knotVerts P₁ P₂ Q₁ Q₂ ∧ ∀ f ∈ F, ¬ G.Adj f v}) ∨ (a₁ ∈ {v | v ∈ knotVerts P₁ P₂ Q₁ Q₂ ∧ ∀ f ∈ F, ¬ G.Adj f v} ∧ b₂ ∈ {v | v ∈ knotVerts P₁ P₂ Q₁ Q₂ ∧ ∀ f ∈ F, ¬ G.Adj f v})))) :
    (∃ f ∈ F, ResolvesKnot G P₁ P₂ Q₁ Q₂ {v | v ∈ knotVerts P₁ P₂ Q₁ Q₂ ∧ G.Adj f v}) ∨
    UpToKnotSymmetry (fun A B C D => KnotOutcome2 G A B C D F) P₁ P₂ Q₁ Q₂ ∨
    UpToKnotSymmetry (fun A B C D => KnotOutcome3 G A B C D F) P₁ P₂ Q₁ Q₂ ∨
    UpToKnotSymmetry (fun A B C D => KnotOutcome4 G A B C D F) P₁ P₂ Q₁ Q₂ :=
  SPGT.S9D.K3.K3main G hG P₁ P₂ Q₁ Q₂ hK hEnl hOv F hFconn hFdisj hFnl hP hQ hmaj hX
