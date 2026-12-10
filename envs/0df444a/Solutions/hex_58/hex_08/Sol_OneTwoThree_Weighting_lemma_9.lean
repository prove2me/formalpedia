-- Prove2me | solution 1 for OneTwoThree.Weighting.lemma_9
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-12-10T02:39:34.207017+00:00
-- url     : https://prove2.me/submissions/b267cd9f-0e46-45dd-864e-9f6624499c0e

import Mathlib
import Definitions.hex_e6.hex_4f.Def_OneTwoThree_Weighting_Setting
import Theorems.hex_7b.hex_1b.Thm_OneTwoThree_Weighting_lemma_3
import Theorems.hex_ee.hex_28.Thm_OneTwoThree_Weighting_lemma_5_path

open Finset SimpleGraph OneTwoThree.Weighting

namespace OneTwoThreePortLem9

private lemma one_le_degree_of_connected {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) {x y : V} (hxy : x ≠ y) (v : V) :
    1 ≤ G.degree v := by
  have ⟨u, huv⟩ : ∃ u : V, u ≠ v := if hvx : v = x then ⟨y, hvx ▸ hxy.symm⟩ else ⟨x, Ne.symm hvx⟩
  obtain ⟨p⟩ := hG v u
  cases p with
  | nil => exact absurd rfl huv
  | @cons _ w _ hvw _ =>
    rw [← G.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨w, (G.mem_neighborFinset v w).mpr hvw⟩

private lemma even_sum_of_all_odd {α : Type*} (s : Finset α) (g : α → ℕ)
    (hodd : ∀ x ∈ s, Odd (g x)) : Even (∑ x ∈ s, g x) ↔ Even s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    obtain ⟨k, hk⟩ := hodd a (Finset.mem_insert_self a t)
    have ht := ih (fun x hx => hodd x (Finset.mem_insert_of_mem hx))
    simp only [Nat.even_iff] at ht ⊢; omega

private lemma getVert_mem_iff_bip {V : Type*} [DecidableEq V] {H : SimpleGraph V} {B R : Finset V}
    (hdisj : Disjoint R B) (hBR : ∀ u v, H.Adj u v → (u ∈ R ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ R))
    {u w : V} (p : H.Walk u w) (hu : u ∈ B) :
    ∀ i ≤ p.length, (p.getVert i ∈ B ↔ Even i) ∧ (p.getVert i ∈ R ↔ Odd i) := by
  have hfwd : ∀ j ≤ p.length, (Even j → p.getVert j ∈ B) ∧ (Odd j → p.getVert j ∈ R) := by
    intro j hj; induction j with
    | zero => exact ⟨fun _ => by simpa using hu, fun ho => False.elim (Nat.not_odd_zero ho)⟩
    | succ k ih =>
      obtain ⟨hBe, hRo⟩ := ih (Nat.le_of_succ_le hj)
      have hstep := hBR _ _ (p.adj_getVert_succ hj)
      refine ⟨fun he => ?_, fun ho => ?_⟩
      · have hkR := hRo (Nat.not_even_iff_odd.mp (Nat.even_add_one.mp he))
        exact hstep.elim (·.2) (fun h => absurd hkR (Finset.disjoint_right.mp hdisj h.1))
      · have hkB := hBe (Nat.not_odd_iff_even.mp (Nat.odd_add_one.mp ho))
        exact hstep.elim (fun h => absurd h.1 (Finset.disjoint_right.mp hdisj hkB)) (·.2)
  intro i hi; obtain ⟨hBe, hRo⟩ := hfwd i hi
  refine ⟨⟨fun hB => ?_, hBe⟩, ⟨fun hR => ?_, hRo⟩⟩
  · by_contra hne
    exact Finset.disjoint_right.mp hdisj hB (hRo (Nat.not_even_iff_odd.mp hne))
  · by_contra hno
    exact Finset.disjoint_left.mp hdisj hR (hBe (Nat.not_odd_iff_even.mp hno))

private lemma wdeg_sub_eq_sum_change {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (ω ω' : Sym2 V → ℕ)
    (S : Finset (Sym2 V)) (hSG : ∀ e ∈ S, e ∈ G.edgeSet)
    (hS : ∀ e, e ∉ S → ω' e = ω e) (v : V) :
    (wdeg G ω' v : ℤ) - (wdeg G ω v : ℤ) =
      ∑ e ∈ S, if v ∈ e then ((ω' e : ℤ) - (ω e : ℤ)) else 0 := by
  unfold wdeg
  rw [Nat.cast_sum, Nat.cast_sum, ← Finset.sum_sub_distrib, ← Finset.sum_filter]
  have hsub : ∑ w ∈ G.neighborFinset v, ((ω' s(v, w) : ℤ) - (ω s(v, w) : ℤ)) =
      ∑ w ∈ (G.neighborFinset v).filter (fun w => s(v, w) ∈ S),
        ((ω' s(v, w) : ℤ) - (ω s(v, w) : ℤ)) :=
    (Finset.sum_subset (Finset.filter_subset _ _) fun w hw hnot => by
      have hnS : s(v, w) ∉ S := fun hm => hnot (Finset.mem_filter.mpr ⟨hw, hm⟩)
      rw [hS _ hnS, sub_self]).symm
  rw [hsub]
  refine Finset.sum_bij (fun w _ => s(v, w)) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro w hw
    rw [Finset.mem_filter] at hw ⊢
    exact ⟨hw.2, Sym2.mem_mk_left v w⟩
  · intro w₁ _ w₂ _ heq
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨_, h⟩ | ⟨rfl, rfl⟩
    · exact h
    · rfl
  · intro e he
    rw [Finset.mem_filter] at he
    obtain ⟨w, hw⟩ := Sym2.mem_iff_exists.mp he.2
    have hadj : G.Adj v w := G.mem_edgeSet.mp (hw ▸ hSG e he.1)
    exact ⟨w, Finset.mem_filter.mpr ⟨(G.mem_neighborFinset v w).mpr hadj, hw ▸ he.1⟩, hw.symm⟩

private lemma balanced_step_spec {a b : ℕ} (ha1 : 1 ≤ a) (ha3 : a ≤ 3) (hb1 : 1 ≤ b) (hb3 : b ≤ 3)
    (hsum : a + b ∈ ({3, 4, 5} : Finset ℕ)) :
    let d : ℤ := if a < 3 ∧ 1 < b then 1 else -1
    (d = 1 ∨ d = -1) ∧ 1 ≤ (a : ℤ) + d ∧ (a : ℤ) + d ≤ 3 ∧ 1 ≤ (b : ℤ) - d ∧ (b : ℤ) - d ≤ 3 := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hsum; dsimp only; split_ifs <;> omega

end OneTwoThreePortLem9

theorem solution {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v₀ : V) (_hconn : (G.induce ({v₀}ᶜ : Set V)).Connected)
    (R B : Finset V) (hRB : IsGoodPartition G {v₀}ᶜ R B)
    (u₀ : V) (hu₀ : u₀ ∈ R) (hN : G.neighborFinset v₀ ∩ R = {u₀})
    (hpath : ∃ a b : V, a ∈ G.neighborFinset v₀ ∩ B ∧ b ∈ G.neighborFinset v₀ ∩ B ∧
      ∃ q : (G.between (R : Set V) (B : Set V)).Walk a b,
        q.IsPath ∧ 0 < q.length ∧ u₀ ∉ q.support) :
    ∃ ω : Sym2 V → ℕ, IsWeighting G 3 ω ∧ IsVertexColoring G ω := by
  classical
  rcases hRB with ⟨hdisj, hunion, hRindep, hbip_conn, hBeven⟩
  have hv₀_notR : v₀ ∉ R := fun h => by
    have : v₀ ∈ R ∪ B := Finset.mem_union_left B h
    rw [hunion] at this; simp at this
  have hv₀_notB : v₀ ∉ B := fun h => by
    have : v₀ ∈ R ∪ B := Finset.mem_union_right R h
    rw [hunion] at this; simp at this
  have hmem_RB : ∀ {x : V}, x ≠ v₀ → x ∈ R ∨ x ∈ B := fun {x} hx => by
    have : x ∈ R ∪ B := by rw [hunion]; simp [hx]
    exact Finset.mem_union.mp this
  have hu₀_adj : G.Adj v₀ u₀ := by
    have : u₀ ∈ G.neighborFinset v₀ ∩ R := by rw [hN]; simp
    exact (G.mem_neighborFinset v₀ u₀).mp (Finset.mem_inter.mp this).1
  have hu₀_ne_v₀ : u₀ ≠ v₀ := fun h => hv₀_notR (h ▸ hu₀)
  let W : Finset V := R ∪ B
  let H : SimpleGraph ↥W := (G.between (R : Set V) (B : Set V)).induce (W : Set V)
  let B_W : Finset ↥W := univ.filter fun x => x.1 ∈ B
  let R_W : Finset ↥W := univ.filter fun x => x.1 ∈ R
  have hdisj_W : Disjoint R_W B_W :=
    Finset.disjoint_left.mpr fun x h1 h2 =>
      Finset.disjoint_left.mp hdisj (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  have hH_bip_sides : ∀ u v : ↥W, H.Adj u v → (u ∈ R_W ∧ v ∈ B_W) ∨ (u ∈ B_W ∧ v ∈ R_W) := by
    intro u v huv
    simp only [R_W, B_W, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases huv.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨Finset.mem_coe.mp h1, Finset.mem_coe.mp h2⟩
    · exact Or.inr ⟨Finset.mem_coe.mp h1, Finset.mem_coe.mp h2⟩
  have hH_bip : ∀ u v : ↥W, H.Adj u v → (u ∈ B_W ↔ v ∉ B_W) := by
    intro u v huv
    rcases hH_bip_sides u v huv with ⟨huR, hvB⟩ | ⟨huB, hvR⟩
    · simp [Finset.disjoint_left.mp hdisj_W huR, hvB]
    · simp [huB, Finset.disjoint_left.mp hdisj_W hvR]
  have hB_W_card : #B_W = #B := by
    refine Finset.card_bij (fun x _ => x.1) (fun x hx => (Finset.mem_filter.mp hx).2)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun v hv => ⟨⟨v, Finset.mem_union_right R hv⟩, by simp [B_W, hv], rfl⟩)
  -- Lift path q from G.between R B into H = (G.between R B).induce W
  obtain ⟨a₀, b₀, ha₀_mem, hb₀_mem, q₀, hq₀_path, hq₀_pos, hq₀_avoid⟩ := hpath
  have ha₀_adj : G.Adj v₀ a₀ := (G.mem_neighborFinset v₀ a₀).mp (Finset.mem_inter.mp ha₀_mem).1
  have ha₀B : a₀ ∈ B := (Finset.mem_inter.mp ha₀_mem).2
  have hb₀_adj : G.Adj v₀ b₀ := (G.mem_neighborFinset v₀ b₀).mp (Finset.mem_inter.mp hb₀_mem).1
  have hb₀B : b₀ ∈ B := (Finset.mem_inter.mp hb₀_mem).2
  have hq₀_in_W : ∀ x ∈ q₀.support, x ∈ W := by
    have hmem_step : ∀ {y z : V}, (G.between (R : Set V) (B : Set V)).Adj y z → y ∈ W ∧ z ∈ W := by
      intro y z hyz
      rcases hyz.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨Finset.mem_union_left B (Finset.mem_coe.mp h1), Finset.mem_union_right R (Finset.mem_coe.mp h2)⟩
      · exact ⟨Finset.mem_union_right R (Finset.mem_coe.mp h1), Finset.mem_union_left B (Finset.mem_coe.mp h2)⟩
    have hgen : ∀ {a b : V} (q : (G.between (R : Set V) (B : Set V)).Walk a b),
        b ∈ W → ∀ x ∈ q.support, x ∈ W := by
      intro a b q hbW
      induction q with
      | nil => intro x hx; simp only [Walk.support_nil, List.mem_singleton] at hx; exact hx ▸ hbW
      | @cons _ y _ hyz q' ih =>
        intro x hx; rcases List.mem_cons.mp hx with rfl | ht
        · exact (hmem_step hyz).1
        · exact ih hbW x ht
    exact hgen q₀ (Finset.mem_union_right R hb₀B)
  let v₁₀ : ↥W := ⟨a₀, Finset.mem_union_right R ha₀B⟩
  let vₖ₀ : ↥W := ⟨b₀, Finset.mem_union_right R hb₀B⟩
  let u₀W : ↥W := ⟨u₀, Finset.mem_union_left B hu₀⟩
  let p₀ : H.Walk v₁₀ vₖ₀ := q₀.induce (W : Set V) (fun x hx => hq₀_in_W x hx)
  have hp₀_map : p₀.support.map Subtype.val = q₀.support := by
    dsimp only [p₀]
    rw [SimpleGraph.Walk.support_induce]
    exact List.unattach_attachWith
  have hp₀_path : p₀.IsPath := by
    rw [SimpleGraph.Walk.isPath_def]
    exact List.Nodup.of_map Subtype.val (hp₀_map ▸ hq₀_path.support_nodup)
  have hp₀_pos : 0 < p₀.length := by
    have h1 : p₀.support.length = q₀.support.length := by rw [← hp₀_map, List.length_map]
    rw [SimpleGraph.Walk.length_support, SimpleGraph.Walk.length_support] at h1
    omega
  have hp₀_avoid : u₀W ∉ p₀.support := by
    intro hm
    have : u₀ ∈ p₀.support.map Subtype.val := List.mem_map.mpr ⟨u₀W, hm, rfl⟩
    rw [hp₀_map] at this
    exact hq₀_avoid this
  -- Step 1: Apply Lemma 3 to G[B]
  let GB : SimpleGraph ↥B := G.induce (B : Set V)
  have hdeg_H : ∀ (v : V) (hvB : v ∈ B),
      H.degree ⟨v, Finset.mem_union_right R hvB⟩ = #(G.neighborFinset v ∩ R) := by
    intro v hvB
    rw [← H.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun u _ => u.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
    · intro u hu; rw [H.mem_neighborFinset] at hu
      rcases hu.2 with ⟨hvR, _⟩ | ⟨_, huR⟩
      · exact absurd (Finset.mem_coe.mp hvR) (Finset.disjoint_right.mp hdisj hvB)
      · exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset v u.1).mpr hu.1, Finset.mem_coe.mp huR⟩
    · intro u hu; rw [Finset.mem_inter, G.mem_neighborFinset] at hu
      refine ⟨⟨u, Finset.mem_union_left B hu.2⟩, ?_, rfl⟩
      rw [H.mem_neighborFinset]; exact ⟨hu.1, Or.inr ⟨hvB, hu.2⟩⟩
  let hB_fn : ↥B → ℕ := fun v => 2 * #(G.neighborFinset v.1 ∩ R) + if G.Adj v₀ v.1 then 2 else 0
  have hhB : ∀ v : ↥B, Even (hB_fn v) := fun v => by
    dsimp only [hB_fn]; split_ifs
    · exact (even_two_mul _).add ⟨1, rfl⟩
    · rw [add_zero]; exact even_two_mul _
  obtain ⟨ω₁, f, hω₁, hf_odd, hf_adj, hf_diff⟩ := OneTwoThree.Weighting.lemma_3 GB hB_fn hhB
  let β : ∀ x ∈ B, ℤ := fun x hx =>
    (f ⟨x, hx⟩ : ℤ) - (wdeg GB ω₁ ⟨x, hx⟩ : ℤ) - 2 * (#(G.neighborFinset x ∩ R) : ℤ)
  have hβ_mem : ∀ (x : V) (hx : x ∈ B), G.Adj v₀ x → β x hx = 1 ∨ β x hx = 3 := by
    intro x hx hadj
    have hd := hf_diff ⟨x, hx⟩; dsimp only [hB_fn] at hd
    simp only [hadj, ↓reduceIte] at hd
    rw [abs_eq (by norm_num : (0 : ℤ) ≤ 1)] at hd
    dsimp only [β]; omega
  -- Helper that handles the ordered pair (v₁, vₖ) with β v₁ = β vₖ ∨ (β v₁ = 3 ∧ β vₖ = 1)
  suffices hmain : ∀ (v₁ vₖ : ↥W) (hv₁B : v₁.1 ∈ B) (hvₖB : vₖ.1 ∈ B),
      G.Adj v₀ v₁.1 → G.Adj v₀ vₖ.1 →
      ∀ (p : H.Walk v₁ vₖ), p.IsPath → 0 < p.length → u₀W ∉ p.support →
      (β v₁.1 hv₁B = β vₖ.1 hvₖB ∨ (β v₁.1 hv₁B = 3 ∧ β vₖ.1 hvₖB = 1)) →
      ∃ ω : Sym2 V → ℕ, IsWeighting G 3 ω ∧ IsVertexColoring G ω by
    rcases hβ_mem a₀ ha₀B ha₀_adj with h1 | h1 <;> rcases hβ_mem b₀ hb₀B hb₀_adj with h2 | h2
    · exact hmain v₁₀ vₖ₀ ha₀B hb₀B ha₀_adj hb₀_adj p₀ hp₀_path hp₀_pos hp₀_avoid (Or.inl (h1.trans h2.symm))
    · exact hmain vₖ₀ v₁₀ hb₀B ha₀B hb₀_adj ha₀_adj p₀.reverse hp₀_path.reverse
        (by simpa using hp₀_pos) (by simpa [SimpleGraph.Walk.support_reverse] using hp₀_avoid)
        (Or.inr ⟨h2, h1⟩)
    · exact hmain v₁₀ vₖ₀ ha₀B hb₀B ha₀_adj hb₀_adj p₀ hp₀_path hp₀_pos hp₀_avoid (Or.inr ⟨h1, h2⟩)
    · exact hmain v₁₀ vₖ₀ ha₀B hb₀B ha₀_adj hb₀_adj p₀ hp₀_path hp₀_pos hp₀_avoid (Or.inl (h1.trans h2.symm))
  intro v₁ vₖ hv₁B hvₖB hv₁_adj hvₖ_adj p hp hp_pos hp_avoid hβ_ord
  have hv₁_BW : v₁ ∈ B_W := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv₁B⟩
  have hvₖ_BW : vₖ ∈ B_W := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvₖB⟩
  have hL_even : Even p.length := by
    have hiff := (OneTwoThreePortLem9.getVert_mem_iff_bip hdisj_W hH_bip_sides p hv₁_BW p.length le_rfl).1
    rw [SimpleGraph.Walk.getVert_length] at hiff
    exact hiff.mp hvₖ_BW
  have hL_two : 2 ≤ p.length := by obtain ⟨m, hm⟩ := hL_even; omega
  have hv₁_ne_vₖ : v₁ ≠ vₖ := fun h => by
    have h0 : (0 : ℕ) = p.length := hp.getVert_injOn (by simp) (by simp)
      (by simpa [SimpleGraph.Walk.getVert_zero, SimpleGraph.Walk.getVert_length] using h)
    omega
  have hv₁_ne_vₖ_val : v₁.1 ≠ vₖ.1 := fun h => hv₁_ne_vₖ (Subtype.ext h)
  have hu₀_ne_v₁ : u₀ ≠ v₁.1 := fun h => Finset.disjoint_left.mp hdisj hu₀ (h ▸ hv₁B)
  have hu₀_ne_vₖ : u₀ ≠ vₖ.1 := fun h => Finset.disjoint_left.mp hdisj hu₀ (h ▸ hvₖB)
  have hdeg_pos : ∀ x : ↥W, 1 ≤ H.degree x :=
    OneTwoThreePortLem9.one_le_degree_of_connected hbip_conn hv₁_ne_vₖ
  -- Step 2: Define caseB, R'_W, and star weights val₀ on edges incident to v₀
  let caseB : Prop := β v₁.1 hv₁B = 3 ∧ β vₖ.1 hvₖB = 1
  let R'_W : Finset ↥W := if caseB then {u₀W} else ∅
  have hR'_sub : R'_W ⊆ B_Wᶜ := by
    dsimp only [R'_W]; split_ifs
    · intro x hx; rw [Finset.mem_singleton] at hx; subst hx
      rw [Finset.mem_compl]; simp [B_W, u₀W, Finset.disjoint_left.mp hdisj hu₀]
    · exact Finset.empty_subset _
  let val₀ : V → ℕ := fun x => if caseB ∧ (x = u₀ ∨ x = v₁.1) then 3 else 2
  have hval₀_v₀_even : Even (∑ w ∈ G.neighborFinset v₀, val₀ w) := by
    rw [← ZMod.natCast_eq_zero_iff_even, Nat.cast_sum]
    by_cases hcb : caseB
    · have hu₀_memN : u₀ ∈ G.neighborFinset v₀ := (G.mem_neighborFinset v₀ u₀).mpr hu₀_adj
      have hv₁_memN : v₁.1 ∈ G.neighborFinset v₀ := (G.mem_neighborFinset v₀ v₁.1).mpr hv₁_adj
      have hterm : ∀ w ∈ G.neighborFinset v₀, (val₀ w : ZMod 2) =
          if w = u₀ ∨ w = v₁.1 then 1 else 0 := fun w _ => by
        dsimp only [val₀]; by_cases h : w = u₀ ∨ w = v₁.1 <;> simp [hcb, h] <;> decide
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
      have hfilt : (G.neighborFinset v₀).filter (fun w => w = u₀ ∨ w = v₁.1) = {u₀, v₁.1} := by
        ext w; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun h => h.2, by rintro (rfl | rfl); exacts [⟨hu₀_memN, Or.inl rfl⟩, ⟨hv₁_memN, Or.inr rfl⟩]⟩
      rw [hfilt, Finset.sum_pair hu₀_ne_v₁]; decide
    · have hterm : ∀ w ∈ G.neighborFinset v₀, (val₀ w : ZMod 2) = 0 := fun w _ => by
        dsimp only [val₀]; simp [hcb]; decide
      rw [Finset.sum_congr rfl hterm, Finset.sum_const_zero]
  -- Step 3: Define α on W and apply lemma_5_path to H
  let α : ↥W → ℕ := fun x =>
    if hx : x.1 ∈ B then f ⟨x.1, hx⟩ - wdeg GB ω₁ ⟨x.1, hx⟩ - (if G.Adj v₀ x.1 then val₀ x.1 else 0)
    else 0
  have hα_spec : ∀ (x : ↥W) (hxB : x.1 ∈ B),
      wdeg GB ω₁ ⟨x.1, hxB⟩ + (if G.Adj v₀ x.1 then val₀ x.1 else 0) + α x = f ⟨x.1, hxB⟩ ∧
      (if caseB ∧ x = v₁ then α x = 2 * H.degree x
       else α x = 2 * H.degree x - 1 ∨ α x = 2 * H.degree x + 1) := by
    intro x hxB
    have hdeg_eq : H.degree x = #(G.neighborFinset x.1 ∩ R) := by
      have : x = ⟨x.1, Finset.mem_union_right R hxB⟩ := rfl
      rw [this]; exact hdeg_H x.1 hxB
    have hd_pos : 1 ≤ #(G.neighborFinset x.1 ∩ R) := hdeg_eq ▸ hdeg_pos x
    have hdiff := hf_diff ⟨x.1, hxB⟩; dsimp only [hB_fn] at hdiff
    rw [abs_eq (by norm_num : (0 : ℤ) ≤ 1)] at hdiff
    have hx_ne_u₀ : x.1 ≠ u₀ := fun h => Finset.disjoint_left.mp hdisj hu₀ (h ▸ hxB)
    have hαx : α x = f ⟨x.1, hxB⟩ - wdeg GB ω₁ ⟨x.1, hxB⟩ - (if G.Adj v₀ x.1 then val₀ x.1 else 0) := by
      simp [α, hxB]
    rw [hαx, hdeg_eq]
    by_cases hadj : G.Adj v₀ x.1
    · simp only [hadj, ↓reduceIte] at hdiff ⊢
      by_cases hcbx : caseB ∧ x = v₁
      · rcases hcbx with ⟨hcb, rfl⟩
        have hβx : β x.1 hxB = 3 := hcb.1
        have hvx : val₀ x.1 = 3 := by simp [val₀, hcb]
        simp only [hcb, and_self, ↓reduceIte]
        rw [hvx]
        dsimp only [β] at hβx; omega
      · have hvx : val₀ x.1 = 2 := by
          have hn : ¬ (caseB ∧ (x.1 = u₀ ∨ x.1 = v₁.1)) := by
            rintro ⟨hc, h1 | h2⟩
            · exact hx_ne_u₀ h1
            · exact hcbx ⟨hc, Subtype.ext h2⟩
          exact if_neg hn
        simp only [hcbx, ↓reduceIte, hvx]; omega
    · simp only [hadj, ↓reduceIte, add_zero, Nat.sub_zero] at hdiff ⊢
      have hncb : ¬ (caseB ∧ x = v₁) := fun hc => hadj (hc.2 ▸ hv₁_adj)
      simp only [hncb, ↓reduceIte]; omega
  have hα_range : ∀ x ∈ B_W, (α x : ℤ) = 2 * (H.degree x : ℤ) - 1 ∨
      (α x : ℤ) = 2 * (H.degree x : ℤ) ∨ (α x : ℤ) = 2 * (H.degree x : ℤ) + 1 := by
    intro x hx; have hxB : x.1 ∈ B := (Finset.mem_filter.mp hx).2
    have hspec := (hα_spec x hxB).2; have hd := hdeg_pos x
    split_ifs at hspec
    · exact Or.inr (Or.inl (by omega))
    · rcases hspec with h1 | h1
      · exact Or.inl (by omega)
      · exact Or.inr (Or.inr (by omega))
  have hα_even : Even (#R'_W + ∑ x ∈ B_W, α x) := by
    by_cases hcb : caseB
    · have hR'_card : #R'_W = 1 := by simp [R'_W, hcb]
      rw [hR'_card, ← Finset.add_sum_erase _ _ hv₁_BW]
      have hα₁ : α v₁ = 2 * H.degree v₁ := by
        have hs := (hα_spec v₁ hv₁B).2; simp only [hcb, and_self, ↓reduceIte] at hs; exact hs
      have herase : ¬ Even (∑ x ∈ B_W.erase v₁, α x) := by
        rw [OneTwoThreePortLem9.even_sum_of_all_odd]
        · rw [Finset.card_erase_of_mem hv₁_BW, hB_W_card]
          have hpos : 1 ≤ #B := Finset.card_pos.mpr ⟨v₁.1, hv₁B⟩
          obtain ⟨m, hm⟩ := hBeven; simp only [Nat.even_iff]; omega
        · intro x hx
          have hxB : x.1 ∈ B := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hx)).2
          have hs := (hα_spec x hxB).2; have hd := hdeg_pos x
          simp only [Finset.ne_of_mem_erase hx, and_false, ↓reduceIte] at hs
          rcases hs with h1 | h1 <;> rw [Nat.odd_iff] <;> omega
      rw [Nat.even_iff] at herase ⊢; omega
    · have hR'_card : #R'_W = 0 := by simp [R'_W, hcb]
      rw [hR'_card, zero_add, OneTwoThreePortLem9.even_sum_of_all_odd]
      · rw [hB_W_card]; exact hBeven
      · intro x hx
        have hxB : x.1 ∈ B := (Finset.mem_filter.mp hx).2
        have hs := (hα_spec x hxB).2; have hd := hdeg_pos x
        simp only [hcb, false_and, ↓reduceIte] at hs
        rcases hs with h1 | h1 <;> rw [Nat.odd_iff] <;> omega
  obtain ⟨ω₃, hω₃, hω₃_Reven, hω₃_Rodd, hω₃_B, hω₃_s1, hω₃_s3, hω₃_mid, hω₃_e1, hω₃_e3⟩ :=
    OneTwoThree.Weighting.lemma_5_path H hbip_conn B_W hH_bip α hα_range R'_W hR'_sub hα_even
      p hp hL_two hv₁_BW hvₖ_BW
  -- Step 4: Glue ω₁, val₀, ω₃ into base weighting ω on G
  let wPair : V → V → ℕ := fun u v =>
    if u = v₀ then val₀ v
    else if v = v₀ then val₀ u
    else if hu : u ∈ B then
      if hv : v ∈ B then ω₁ s(⟨u, hu⟩, ⟨v, hv⟩)
      else if hvR : v ∈ R then ω₃ s(⟨u, Finset.mem_union_right R hu⟩, ⟨v, Finset.mem_union_left B hvR⟩)
      else 2
    else if huR : u ∈ R then
      if hv : v ∈ B then ω₃ s(⟨u, Finset.mem_union_left B huR⟩, ⟨v, Finset.mem_union_right R hv⟩)
      else 2
    else 2
  have hwPair_symm : ∀ u v, wPair u v = wPair v u := fun u v => by
    dsimp only [wPair]
    by_cases hu0 : u = v₀ <;> by_cases hv0 : v = v₀
    · subst hu0; subst hv0; simp
    · simp [hu0, hv0]
    · simp [hu0, hv0]
    · simp only [hu0, hv0, ↓reduceIte]
      by_cases huB : u ∈ B <;> by_cases hvB : v ∈ B
      · simp only [huB, hvB, ↓reduceDIte]; rw [Sym2.eq_swap]
      · by_cases hvR : v ∈ R
        · simp only [huB, hvB, hvR, ↓reduceDIte]; rw [Sym2.eq_swap]
        · simp [huB, hvB, hvR]
      · by_cases huR : u ∈ R
        · simp only [huB, hvB, huR, ↓reduceDIte]; rw [Sym2.eq_swap]
        · simp [huB, hvB, huR]
      · simp [huB, hvB]
  let ω : Sym2 V → ℕ := Sym2.lift ⟨wPair, hwPair_symm⟩
  have hω_bdd : IsWeighting G 3 ω := by
    intro e he; induction e using Sym2.ind with | _ u v =>
    have hadj : G.Adj u v := G.mem_edgeSet.mp he
    change wPair u v ∈ Finset.Icc 1 3; dsimp only [wPair]
    by_cases hu0 : u = v₀
    · simp only [hu0, ↓reduceIte, val₀]; split_ifs <;> simp
    · by_cases hv0 : v = v₀
      · simp only [hu0, hv0, ↓reduceIte, val₀]; split_ifs <;> simp
      · simp only [hu0, hv0, ↓reduceIte]
        rcases hmem_RB hu0 with huR | huB <;> rcases hmem_RB hv0 with hvR | hvB
        · exact absurd hadj (hRindep huR hvR hadj.ne)
        · have huNB : u ∉ B := Finset.disjoint_left.mp hdisj huR
          simp only [huNB, huR, hvB, ↓reduceDIte]
          exact hω₃ _ (H.mem_edgeSet.mpr ⟨hadj, Or.inl ⟨huR, hvB⟩⟩)
        · have hvNB : v ∉ B := Finset.disjoint_left.mp hdisj hvR
          simp only [huB, hvNB, hvR, ↓reduceDIte]
          exact hω₃ _ (H.mem_edgeSet.mpr ⟨hadj, Or.inr ⟨huB, hvR⟩⟩)
        · simp only [huB, hvB, ↓reduceDIte]
          exact hω₁ _ (GB.mem_edgeSet.mpr hadj)
  have hω_v₀_even : Even (wdeg G ω v₀) := by
    have heq : wdeg G ω v₀ = ∑ w ∈ G.neighborFinset v₀, val₀ w := by
      unfold wdeg; refine Finset.sum_congr rfl fun w _ => by
        change wPair v₀ w = _; simp only [wPair, ↓reduceIte]
    rw [heq]; exact hval₀_v₀_even
  have hω_B : ∀ (x : V) (hxB : x ∈ B), wdeg G ω x = f ⟨x, hxB⟩ := by
    intro x hxB
    have hx0 : x ≠ v₀ := fun h => hv₀_notB (h ▸ hxB)
    have hxNR : x ∉ R := Finset.disjoint_right.mp hdisj hxB
    have hsplit1 : G.neighborFinset x =
        ((G.neighborFinset x).filter (· ∈ B)) ∪
        (((G.neighborFinset x).filter (· ∈ R)) ∪ ((G.neighborFinset x).filter (· = v₀))) := by
      ext w; simp only [Finset.mem_union, Finset.mem_filter, G.mem_neighborFinset]
      constructor
      · intro hadj
        by_cases hw0 : w = v₀
        · exact Or.inr (Or.inr ⟨hadj, hw0⟩)
        · rcases hmem_RB hw0 with hwR | hwB
          · exact Or.inr (Or.inl ⟨hadj, hwR⟩)
          · exact Or.inl ⟨hadj, hwB⟩
      · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    have hd1 : Disjoint ((G.neighborFinset x).filter (· ∈ B))
        (((G.neighborFinset x).filter (· ∈ R)) ∪ ((G.neighborFinset x).filter (· = v₀))) :=
      Finset.disjoint_left.mpr fun w h1 h2 => by
        have hwB : w ∈ B := (Finset.mem_filter.mp h1).2
        rcases Finset.mem_union.mp h2 with hR | h0
        · exact Finset.disjoint_left.mp hdisj (Finset.mem_filter.mp hR).2 hwB
        · exact hv₀_notB ((Finset.mem_filter.mp h0).2 ▸ hwB)
    have hd2 : Disjoint ((G.neighborFinset x).filter (· ∈ R))
        ((G.neighborFinset x).filter (· = v₀)) :=
      Finset.disjoint_left.mpr fun w h1 h2 => hv₀_notR ((Finset.mem_filter.mp h2).2 ▸ (Finset.mem_filter.mp h1).2)
    have hpartB : ∑ w ∈ (G.neighborFinset x).filter (· ∈ B), ω s(x, w) = wdeg GB ω₁ ⟨x, hxB⟩ := by
      unfold wdeg
      refine Finset.sum_bij (fun w hw => ⟨w, (Finset.mem_filter.mp hw).2⟩) ?_
        (fun _ _ _ _ h => congr_arg Subtype.val h) ?_ ?_
      · intro w hw; rw [Finset.mem_filter, G.mem_neighborFinset] at hw
        exact (GB.mem_neighborFinset ⟨x, hxB⟩ ⟨w, hw.2⟩).mpr hw.1
      · intro u hu; rw [GB.mem_neighborFinset] at hu
        exact ⟨u.1, Finset.mem_filter.mpr ⟨(G.mem_neighborFinset x u.1).mpr hu, u.2⟩, rfl⟩
      · intro w hw
        have hwB : w ∈ B := (Finset.mem_filter.mp hw).2
        have hw0 : w ≠ v₀ := fun h => hv₀_notB (h ▸ hwB)
        change wPair x w = _; simp only [wPair, hx0, hw0, hxB, hwB, ↓reduceIte, ↓reduceDIte]
    have hpartR : ∑ w ∈ (G.neighborFinset x).filter (· ∈ R), ω s(x, w) =
        wdeg H ω₃ ⟨x, Finset.mem_union_right R hxB⟩ := by
      unfold wdeg
      refine Finset.sum_bij (fun w hw => ⟨w, Finset.mem_union_left B (Finset.mem_filter.mp hw).2⟩) ?_
        (fun _ _ _ _ h => congr_arg Subtype.val h) ?_ ?_
      · intro w hw; rw [Finset.mem_filter, G.mem_neighborFinset] at hw
        rw [H.mem_neighborFinset]; exact ⟨hw.1, Or.inr ⟨hxB, hw.2⟩⟩
      · intro u hu; rw [H.mem_neighborFinset] at hu
        rcases hu.2 with ⟨hxR', _⟩ | ⟨_, huR⟩
        · exact absurd (Finset.mem_coe.mp hxR') hxNR
        · exact ⟨u.1, Finset.mem_filter.mpr ⟨(G.mem_neighborFinset x u.1).mpr hu.1, Finset.mem_coe.mp huR⟩, rfl⟩
      · intro w hw
        have hwR : w ∈ R := (Finset.mem_filter.mp hw).2
        have hw0 : w ≠ v₀ := fun h => hv₀_notR (h ▸ hwR)
        have hwNB : w ∉ B := Finset.disjoint_left.mp hdisj hwR
        change wPair x w = _; simp only [wPair, hx0, hw0, hxB, hwNB, hwR, ↓reduceIte, ↓reduceDIte]
    have hpart0 : ∑ w ∈ (G.neighborFinset x).filter (· = v₀), ω s(x, w) =
        if G.Adj v₀ x then val₀ x else 0 := by
      by_cases hadj : G.Adj v₀ x
      · have hsing : (G.neighborFinset x).filter (· = v₀) = {v₀} := by
          ext w; simp only [Finset.mem_filter, G.mem_neighborFinset, Finset.mem_singleton]
          exact ⟨fun h => h.2, fun h => by subst h; exact ⟨hadj.symm, rfl⟩⟩
        rw [hsing, Finset.sum_singleton]; change wPair x v₀ = _
        simp only [wPair, hx0, hadj, ↓reduceIte]
      · have hempty : (G.neighborFinset x).filter (· = v₀) = ∅ := by
          ext w; simp only [Finset.mem_filter, G.mem_neighborFinset, Finset.notMem_empty, iff_false]
          rintro ⟨h1, rfl⟩; exact hadj h1.symm
        simp [hempty, hadj]
    have hx_BW : (⟨x, Finset.mem_union_right R hxB⟩ : ↥W) ∈ B_W :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxB⟩
    have hspec := (hα_spec ⟨x, Finset.mem_union_right R hxB⟩ hxB).1
    dsimp only at hspec
    change ∑ w ∈ G.neighborFinset x, ω s(x, w) = _
    rw [hsplit1, Finset.sum_union hd1, Finset.sum_union hd2, hpartB, hpartR, hpart0,
      hω₃_B _ hx_BW]
    omega
  have hω_R_even : ∀ x ∈ R, Even (wdeg G ω x) := by
    intro x hxR
    have hx0 : x ≠ v₀ := fun h => hv₀_notR (h ▸ hxR)
    have hxNB : x ∉ B := Finset.disjoint_left.mp hdisj hxR
    have hsplit : G.neighborFinset x =
        ((G.neighborFinset x).filter (· ∈ B)) ∪ ((G.neighborFinset x).filter (· = v₀)) := by
      ext w; simp only [Finset.mem_union, Finset.mem_filter, G.mem_neighborFinset]
      constructor
      · intro hadj
        by_cases hw0 : w = v₀
        · exact Or.inr ⟨hadj, hw0⟩
        · exact Or.inl ⟨hadj, (hmem_RB hw0).resolve_left fun hwR => hRindep hxR hwR hadj.ne hadj⟩
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    have hd : Disjoint ((G.neighborFinset x).filter (· ∈ B)) ((G.neighborFinset x).filter (· = v₀)) :=
      Finset.disjoint_left.mpr fun w h1 h2 =>
        hv₀_notB ((Finset.mem_filter.mp h2).2 ▸ (Finset.mem_filter.mp h1).2)
    have hpart1 : ∑ w ∈ (G.neighborFinset x).filter (· ∈ B), ω s(x, w) =
        wdeg H ω₃ ⟨x, Finset.mem_union_left B hxR⟩ := by
      unfold wdeg
      refine Finset.sum_bij (fun w hw => ⟨w, Finset.mem_union_right R (Finset.mem_filter.mp hw).2⟩) ?_
        (fun _ _ _ _ h => congr_arg Subtype.val h) ?_ ?_
      · intro w hw; rw [Finset.mem_filter, G.mem_neighborFinset] at hw
        rw [H.mem_neighborFinset]; exact ⟨hw.1, Or.inl ⟨hxR, hw.2⟩⟩
      · intro u hu; rw [H.mem_neighborFinset] at hu
        rcases hu.2 with ⟨_, huB⟩ | ⟨hxB', _⟩
        · exact ⟨u.1, Finset.mem_filter.mpr ⟨(G.mem_neighborFinset x u.1).mpr hu.1, Finset.mem_coe.mp huB⟩, rfl⟩
        · exact absurd (Finset.mem_coe.mp hxB') hxNB
      · intro w hw; rw [Finset.mem_filter, G.mem_neighborFinset] at hw
        have hw0 : w ≠ v₀ := fun h => hv₀_notB (h ▸ hw.2)
        change wPair x w = _; simp only [wPair, hx0, hw0, hxNB, hxR, hw.2, ↓reduceIte, ↓reduceDIte]
    have hpart2 : ∑ w ∈ (G.neighborFinset x).filter (· = v₀), ω s(x, w) =
        if G.Adj v₀ x then val₀ x else 0 := by
      by_cases hadj : G.Adj v₀ x
      · have hsing : (G.neighborFinset x).filter (· = v₀) = {v₀} := by
          ext w; simp only [Finset.mem_filter, G.mem_neighborFinset, Finset.mem_singleton]
          exact ⟨fun h => h.2, fun h => by subst h; exact ⟨hadj.symm, rfl⟩⟩
        rw [hsing, Finset.sum_singleton]; change wPair x v₀ = _
        simp only [wPair, hx0, hadj, ↓reduceIte]
      · have hempty : (G.neighborFinset x).filter (· = v₀) = ∅ := by
          ext w; simp only [Finset.mem_filter, G.mem_neighborFinset, Finset.notMem_empty, iff_false]
          rintro ⟨h1, rfl⟩; exact hadj h1.symm
        simp [hempty, hadj]
    have hsum_eq : wdeg G ω x = wdeg H ω₃ ⟨x, Finset.mem_union_left B hxR⟩ +
        if G.Adj v₀ x then val₀ x else 0 := by
      change ∑ w ∈ G.neighborFinset x, ω s(x, w) = _
      rw [hsplit, Finset.sum_union hd, hpart1, hpart2]
    rw [hsum_eq]
    by_cases hxu : x = u₀
    · subst hxu
      simp only [hu₀_adj, ↓reduceIte, val₀]
      by_cases hcb : caseB
      · simp only [hcb, true_or, and_self, ↓reduceIte]
        have hodd := hω₃_Rodd u₀W (by simp [R'_W, hcb])
        exact hodd.add_odd ⟨1, rfl⟩
      · simp only [hcb, false_and, ↓reduceIte]
        have hev := hω₃_Reven u₀W (by simp [R'_W, hcb, B_W, u₀W, hxNB])
        exact hev.add ⟨1, rfl⟩
    · have hna : ¬ G.Adj v₀ x := fun hadj => by
        have hmem : x ∈ G.neighborFinset v₀ ∩ R := Finset.mem_inter.mpr ⟨(G.mem_neighborFinset v₀ x).mpr hadj, hxR⟩
        rw [hN, Finset.mem_singleton] at hmem; exact hxu hmem
      simp only [hna, ↓reduceIte, add_zero]
      have hmemSdiff : (⟨x, Finset.mem_union_left B hxR⟩ : ↥W) ∈ B_Wᶜ \ R'_W := by
        rw [Finset.mem_sdiff, Finset.mem_compl]
        refine ⟨by simp [B_W, hxNB], ?_⟩
        dsimp only [R'_W]; split_ifs
        · simp [u₀W, Subtype.ext_iff, hxu]
        · simp
      exact hω₃_Reven _ hmemSdiff
  -- Coloring verification helper for any ω' with the same parity/B invariants and wdeg v₀ ≠ wdeg u₀
  have hcoloring : ∀ ω' : Sym2 V → ℕ, IsWeighting G 3 ω' →
      (∀ (x : V) (hxB : x ∈ B), wdeg G ω' x = f ⟨x, hxB⟩) →
      (∀ x ∈ R, Even (wdeg G ω' x)) → Even (wdeg G ω' v₀) →
      wdeg G ω' v₀ ≠ wdeg G ω' u₀ →
      ∃ ω'' : Sym2 V → ℕ, IsWeighting G 3 ω'' ∧ IsVertexColoring G ω'' := by
    intro ω' hbdd hB' hR' hv₀' hne_vu
    have hside_v₀ : ∀ y : V, G.Adj v₀ y → wdeg G ω' v₀ ≠ wdeg G ω' y := by
      intro y hxy heq
      rcases hmem_RB hxy.ne.symm with hyR | hyB
      · have hmem : y ∈ G.neighborFinset v₀ ∩ R := Finset.mem_inter.mpr ⟨(G.mem_neighborFinset v₀ y).mpr hxy, hyR⟩
        rw [hN, Finset.mem_singleton] at hmem; exact hne_vu (hmem ▸ heq)
      · rw [hB' y hyB] at heq; exact Nat.not_even_iff_odd.mpr (hf_odd _) (heq ▸ hv₀')
    refine ⟨ω', hbdd, fun x y hxy heq => ?_⟩
    by_cases hx0 : x = v₀
    · exact hside_v₀ y (hx0 ▸ hxy) (hx0 ▸ heq)
    · by_cases hy0 : y = v₀
      · exact hside_v₀ x (hy0 ▸ hxy.symm) (hy0 ▸ heq.symm)
      · rcases hmem_RB hx0 with hxR | hxB <;> rcases hmem_RB hy0 with hyR | hyB
        · exact hRindep hxR hyR hxy.ne hxy
        · rw [hB' y hyB] at heq; exact Nat.not_even_iff_odd.mpr (hf_odd _) (heq ▸ hR' x hxR)
        · rw [hB' x hxB] at heq; exact Nat.not_even_iff_odd.mpr (hf_odd _) (heq.symm ▸ hR' y hyR)
        · rw [hB' x hxB, hB' y hyB] at heq; exact hf_adj ⟨x, hxB⟩ ⟨y, hyB⟩ hxy heq
  by_cases hconf : wdeg G ω v₀ = wdeg G ω u₀
  swap
  · exact hcoloring ω hω_bdd hω_B hω_R_even hω_v₀_even hconf
  -- Step 5: Resolve conflict wdeg G ω v₀ = wdeg G ω u₀ by adjusting along cycle v₀ - v₁ - ... - vₖ - v₀
  let eStart : Sym2 V := s(v₀, v₁.1)
  let eEnd : Sym2 V := s(v₀, vₖ.1)
  let pEdgeH : Fin p.length → Sym2 ↥W := fun j => s(p.getVert j.1, p.getVert (j.1 + 1))
  let pEdge : Fin p.length → Sym2 V := fun j => s((p.getVert j.1).1, (p.getVert (j.1 + 1)).1)
  have hpEdge_inj : Function.Injective pEdge := fun j₁ j₂ heq => by
    rcases Sym2.eq_iff.mp heq with ⟨ha, _⟩ | ⟨ha, hb⟩
    · exact Fin.ext (hp.getVert_injOn (by simp [j₁.2.le]) (by simp [j₂.2.le]) (Subtype.ext ha))
    · have h1 := hp.getVert_injOn (by simp [j₁.2.le]) (by simp [Nat.succ_le_of_lt j₂.2]) (Subtype.ext ha)
      have h2 := hp.getVert_injOn (by simp [Nat.succ_le_of_lt j₁.2]) (by simp [j₂.2.le]) (Subtype.ext hb)
      omega
  have heStart_ne_eEnd : eStart ≠ eEnd := fun heq => by
    rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨h, _⟩
    · exact hv₁_ne_vₖ_val h
    · exact hvₖ_adj.ne h
  have hv₀_notMem_pEdge : ∀ j : Fin p.length, v₀ ∉ pEdge j := fun j hm => by
    rcases Sym2.mem_iff.mp hm with h1 | h1
    · have := (p.getVert j.1).2; rw [← h1] at this
      rcases Finset.mem_union.mp this with hR | hB
      · exact hv₀_notR hR
      · exact hv₀_notB hB
    · have := (p.getVert (j.1 + 1)).2; rw [← h1] at this
      rcases Finset.mem_union.mp this with hR | hB
      · exact hv₀_notR hR
      · exact hv₀_notB hB
  have heStart_ne_pEdge : ∀ j : Fin p.length, eStart ≠ pEdge j := fun j h =>
    hv₀_notMem_pEdge j (h ▸ Sym2.mem_mk_left v₀ v₁.1)
  have heEnd_ne_pEdge : ∀ j : Fin p.length, eEnd ≠ pEdge j := fun j h =>
    hv₀_notMem_pEdge j (h ▸ Sym2.mem_mk_left v₀ vₖ.1)
  have hω_eStart : ω eStart = if caseB then 3 else 2 := by
    change wPair v₀ v₁.1 = _; simp [wPair, val₀]
  have hω_eEnd : ω eEnd = 2 := by
    change wPair v₀ vₖ.1 = _
    simp [wPair, val₀, hu₀_ne_vₖ.symm, hv₁_ne_vₖ_val.symm]
  have hω_pEdge : ∀ j : Fin p.length, ω (pEdge j) = ω₃ (pEdgeH j) := fun j => by
    change wPair (p.getVert j.1).1 (p.getVert (j.1 + 1)).1 = ω₃ s(p.getVert j.1, p.getVert (j.1 + 1))
    have hadjH : H.Adj (p.getVert j.1) (p.getVert (j.1 + 1)) := p.adj_getVert_succ j.2
    have hu0 : (p.getVert j.1).1 ≠ v₀ := fun h => hv₀_notMem_pEdge j (by simp [pEdge, h])
    have hv0 : (p.getVert (j.1 + 1)).1 ≠ v₀ := fun h => hv₀_notMem_pEdge j (by simp [pEdge, h])
    dsimp only [wPair]
    simp only [hu0, hv0, ↓reduceIte]
    rcases hH_bip_sides _ _ hadjH with ⟨h1R, h2B⟩ | ⟨h1B, h2R⟩
    · have h1R' : (p.getVert j.1).1 ∈ R := (Finset.mem_filter.mp h1R).2
      have h2B' : (p.getVert (j.1 + 1)).1 ∈ B := (Finset.mem_filter.mp h2B).2
      have h1NB : (p.getVert j.1).1 ∉ B := Finset.disjoint_left.mp hdisj h1R'
      simp only [h1NB, h1R', h2B', ↓reduceDIte]
    · have h1B' : (p.getVert j.1).1 ∈ B := (Finset.mem_filter.mp h1B).2
      have h2R' : (p.getVert (j.1 + 1)).1 ∈ R := (Finset.mem_filter.mp h2R).2
      have h2NB : (p.getVert (j.1 + 1)).1 ∉ B := Finset.disjoint_left.mp hdisj h2R'
      simp only [h1B', h2NB, h2R', ↓reduceDIte]
  -- Signed deltas along the cycle
  let d₀ : ℤ := if β v₁.1 hv₁B = 3 ∧ β vₖ.1 hvₖB = 3 then 1 else -1
  let dBlue : ℕ → ℤ := fun m =>
    if m = 0 then d₀ else if hm : m < p.length then
      if ω₃ (pEdgeH ⟨m - 1, by omega⟩) < 3 ∧ 1 < ω₃ (pEdgeH ⟨m, hm⟩) then 1 else -1
    else -d₀
  let dPath : Fin p.length → ℤ := fun j => if Even j.1 then -dBlue j.1 else dBlue (j.1 + 1)
  have hd₀_pm : d₀ = 1 ∨ d₀ = -1 := by dsimp only [d₀]; split_ifs <;> simp
  have hdPath_pm : ∀ j : Fin p.length, dPath j = 1 ∨ dPath j = -1 := fun j => by
    dsimp only [dPath, dBlue]; split_ifs <;> rcases hd₀_pm with h1 | h1 <;> simp [h1]
  have hstart_end_bdd :
      1 ≤ (ω eStart : ℤ) + d₀ ∧ (ω eStart : ℤ) + d₀ ≤ 3 ∧
      1 ≤ (ω eEnd : ℤ) + d₀ ∧ (ω eEnd : ℤ) + d₀ ≤ 3 ∧
      1 ≤ (ω (pEdge ⟨0, by omega⟩) : ℤ) - d₀ ∧ (ω (pEdge ⟨0, by omega⟩) : ℤ) - d₀ ≤ 3 ∧
      1 ≤ (ω (pEdge ⟨p.length - 1, by omega⟩) : ℤ) - d₀ ∧
        (ω (pEdge ⟨p.length - 1, by omega⟩) : ℤ) - d₀ ≤ 3 := by
    have hω0_b : ω₃ (pEdgeH ⟨0, by omega⟩) ∈ Finset.Icc 1 3 :=
      hω₃ _ (H.mem_edgeSet.mpr (p.adj_getVert_succ (by omega)))
    have hωL_b : ω₃ (pEdgeH ⟨p.length - 1, by omega⟩) ∈ Finset.Icc 1 3 :=
      hω₃ _ (H.mem_edgeSet.mpr (p.adj_getVert_succ (by omega)))
    rw [Finset.mem_Icc] at hω0_b hωL_b
    have h0_eq : pEdgeH ⟨0, by omega⟩ = s(p.getVert 0, p.getVert 1) := rfl
    have hL_eq : pEdgeH ⟨p.length - 1, by omega⟩ = s(p.getVert (p.length - 1), p.getVert p.length) := by
      simp [pEdgeH, show p.length - 1 + 1 = p.length by omega]
    have hα₁_val : (α v₁ : ℤ) = 2 * (H.degree v₁ : ℤ) + β v₁.1 hv₁B - (if caseB then 3 else 2) := by
      have h1 := congr_arg (Nat.cast (R := ℤ)) (hα_spec v₁ hv₁B).1
      have hdeg_eq : H.degree v₁ = #(G.neighborFinset v₁.1 ∩ R) := hdeg_H v₁.1 hv₁B
      have hv1 : val₀ v₁.1 = if caseB then 3 else 2 := by simp [val₀]
      simp only [hv₁_adj, ↓reduceIte, hv1] at h1
      push_cast at h1; rw [hdeg_eq]; dsimp only [β]; split_ifs at h1 ⊢ <;> omega
    have hαₖ_val : (α vₖ : ℤ) = 2 * (H.degree vₖ : ℤ) + β vₖ.1 hvₖB - 2 := by
      have h1 := congr_arg (Nat.cast (R := ℤ)) (hα_spec vₖ hvₖB).1
      have hdeg_eq : H.degree vₖ = #(G.neighborFinset vₖ.1 ∩ R) := hdeg_H vₖ.1 hvₖB
      have hvk : val₀ vₖ.1 = 2 := by simp [val₀, hu₀_ne_vₖ.symm, hv₁_ne_vₖ_val.symm]
      simp only [hvₖ_adj, ↓reduceIte, hvk] at h1
      push_cast at h1; rw [hdeg_eq]; dsimp only [β]; omega
    rw [hω_eStart, hω_eEnd, hω_pEdge, hω_pEdge, h0_eq, hL_eq]
    rw [h0_eq] at hω0_b; rw [hL_eq] at hωL_b
    rcases hβ_ord with heq | ⟨h1, h2⟩
    · rcases hβ_mem v₁.1 hv₁B hv₁_adj with h1 | h1
      · have h2 : β vₖ.1 hvₖB = 1 := heq.symm.trans h1
        have hncb : ¬ caseB := fun hc => by omega
        have hd0 : d₀ = -1 := by dsimp only [d₀]; split_ifs <;> omega
        simp only [hncb, ↓reduceIte] at hα₁_val ⊢
        have hs := hω₃_s3 (by omega); have he := hω₃_e3 (by omega)
        rw [hd0]; omega
      · have h2 : β vₖ.1 hvₖB = 3 := heq.symm.trans h1
        have hncb : ¬ caseB := fun hc => by omega
        have hd0 : d₀ = 1 := by dsimp only [d₀]; split_ifs <;> omega
        simp only [hncb, ↓reduceIte] at hα₁_val ⊢
        have hs := hω₃_s1 (by omega); have he := hω₃_e1 (by omega)
        rw [hd0]; omega
    · have hcb : caseB := ⟨h1, h2⟩
      have hd0 : d₀ = -1 := by dsimp only [d₀]; split_ifs <;> omega
      simp only [hcb, ↓reduceIte] at hα₁_val ⊢
      have hs := hω₃_s3 (by omega); have he := hω₃_e3 (by omega)
      rw [hd0]; omega
  have hmid_spec : ∀ (m : ℕ) (hm0 : 0 < m) (hmL : m < p.length), Even m →
      1 ≤ (ω₃ (pEdgeH ⟨m - 1, by omega⟩) : ℤ) + dBlue m ∧
        (ω₃ (pEdgeH ⟨m - 1, by omega⟩) : ℤ) + dBlue m ≤ 3 ∧
      1 ≤ (ω₃ (pEdgeH ⟨m, hmL⟩) : ℤ) - dBlue m ∧
        (ω₃ (pEdgeH ⟨m, hmL⟩) : ℤ) - dBlue m ≤ 3 := by
    intro m hm0 hmL hm_ev
    have hmB : p.getVert m ∈ B_W :=
      (OneTwoThreePortLem9.getVert_mem_iff_bip hdisj_W hH_bip_sides p hv₁_BW m (by omega)).1.mpr hm_ev
    have hsum := hω₃_mid m hm0 hmL hmB
    have ha_eq : s(p.getVert (m - 1), p.getVert m) = pEdgeH ⟨m - 1, by omega⟩ := by
      simp [pEdgeH, Nat.sub_add_cancel hm0]
    have hb_eq : s(p.getVert m, p.getVert (m + 1)) = pEdgeH ⟨m, hmL⟩ := rfl
    rw [ha_eq, hb_eq] at hsum
    have ha_b : ω₃ (pEdgeH ⟨m - 1, by omega⟩) ∈ Finset.Icc 1 3 :=
      hω₃ _ (H.mem_edgeSet.mpr (p.adj_getVert_succ (by omega)))
    have hb_b : ω₃ (pEdgeH ⟨m, hmL⟩) ∈ Finset.Icc 1 3 :=
      hω₃ _ (H.mem_edgeSet.mpr (p.adj_getVert_succ hmL))
    rw [Finset.mem_Icc] at ha_b hb_b
    have hspec := OneTwoThreePortLem9.balanced_step_spec ha_b.1 ha_b.2 hb_b.1 hb_b.2 hsum
    have hd_eq : dBlue m =
        if ω₃ (pEdgeH ⟨m - 1, by omega⟩) < 3 ∧ 1 < ω₃ (pEdgeH ⟨m, hmL⟩) then 1 else -1 := by
      dsimp only [dBlue]; simp [show m ≠ 0 by omega, hmL]
    rw [hd_eq]; exact hspec.2
  have hpEdge_bdd : ∀ j : Fin p.length,
      1 ≤ (ω (pEdge j) : ℤ) + dPath j ∧ (ω (pEdge j) : ℤ) + dPath j ≤ 3 := by
    intro ⟨j, hjL⟩; by_cases h0 : j = 0
    · subst h0; dsimp only [dPath, dBlue]; simp only [Even.zero, ↓reduceIte]
      exact ⟨hstart_end_bdd.2.2.2.2.1, hstart_end_bdd.2.2.2.2.2.1⟩
    · by_cases hL1 : j = p.length - 1
      · subst hL1
        have hne : ¬ Even (p.length - 1) := by obtain ⟨m, hm⟩ := hL_even; rw [Nat.even_iff]; omega
        dsimp only [dPath, dBlue]; simp only [hne, ↓reduceIte, show p.length - 1 + 1 = p.length
          by omega, show p.length ≠ 0 by omega, lt_irrefl, ↓reduceDIte]
        exact ⟨hstart_end_bdd.2.2.2.2.2.2.1, hstart_end_bdd.2.2.2.2.2.2.2⟩
      · by_cases hev : Even j
        · have hs := hmid_spec j (by omega) hjL hev
          dsimp only [dPath]; simp only [hev, ↓reduceIte, hω_pEdge ⟨j, hjL⟩]
          have h1 := hs.2.2.1; have h2 := hs.2.2.2; omega
        · have hmL : j + 1 < p.length := by omega
          have hs := hmid_spec (j + 1) (by omega) hmL (Nat.even_add_one.mpr hev)
          dsimp only [dPath]; simp only [hev, ↓reduceIte, hω_pEdge ⟨j, hjL⟩]
          have hidx : (⟨j + 1 - 1, by omega⟩ : Fin p.length) = ⟨j, hjL⟩ := Fin.ext (by simp)
          rw [hidx] at hs; exact ⟨hs.1, hs.2.1⟩
  -- Construct ω' and prove vertex-weight shifts
  let δ : Sym2 V → ℤ := fun e =>
    if e = eStart ∨ e = eEnd then d₀
    else if hex : ∃ j : Fin p.length, e = pEdge j then dPath hex.choose else 0
  have hδ_eStart : δ eStart = d₀ := by simp [δ]
  have hδ_eEnd : δ eEnd = d₀ := by simp [δ]
  have hδ_pEdge : ∀ j : Fin p.length, δ (pEdge j) = dPath j := fun j => by
    have hne : ¬ (pEdge j = eStart ∨ pEdge j = eEnd) := fun h1 =>
      h1.elim (fun h2 => heStart_ne_pEdge j h2.symm) (fun h2 => heEnd_ne_pEdge j h2.symm)
    have hex : ∃ j' : Fin p.length, pEdge j = pEdge j' := ⟨j, rfl⟩
    dsimp only [δ]; simp only [hne, ↓reduceIte, hex, ↓reduceDIte]
    exact congr_arg dPath (hpEdge_inj hex.choose_spec).symm
  let ω' : Sym2 V → ℕ := fun e => ((ω e : ℤ) + δ e).toNat
  have hω'_spec : ∀ e ∈ G.edgeSet, ω' e ∈ Finset.Icc 1 3 ∧ ((ω' e : ℤ) - (ω e : ℤ) = δ e) := by
    intro e he
    have hrange : 1 ≤ (ω e : ℤ) + δ e ∧ (ω e : ℤ) + δ e ≤ 3 := by
      by_cases hs : e = eStart
      · subst hs; rw [hδ_eStart]; exact ⟨hstart_end_bdd.1, hstart_end_bdd.2.1⟩
      · by_cases he' : e = eEnd
        · subst he'; rw [hδ_eEnd]; exact ⟨hstart_end_bdd.2.2.1, hstart_end_bdd.2.2.2.1⟩
        · by_cases hpj : ∃ j : Fin p.length, e = pEdge j
          · obtain ⟨j, rfl⟩ := hpj; rw [hδ_pEdge j]; exact hpEdge_bdd j
          · have h0 : δ e = 0 := by dsimp only [δ]; simp [hs, he', hpj]
            have hb := hω_bdd e he; rw [Finset.mem_Icc] at hb; rw [h0, add_zero]; omega
    dsimp only [ω']; rw [Finset.mem_Icc]; omega
  let S : Finset (Sym2 V) := insert eStart (insert eEnd (univ.image pEdge))
  have hSG : ∀ e ∈ S, e ∈ G.edgeSet := by
    intro e he
    simp only [S, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at he
    rcases he with rfl | rfl | ⟨j, rfl⟩
    · exact G.mem_edgeSet.mpr hv₁_adj
    · exact G.mem_edgeSet.mpr hvₖ_adj
    · exact G.mem_edgeSet.mpr (p.adj_getVert_succ j.2).1
  have hdiff_v : ∀ v : V,
      (wdeg G ω' v : ℤ) - (wdeg G ω v : ℤ) =
        (if v ∈ eStart then d₀ else 0) + (if v ∈ eEnd then d₀ else 0) +
          ∑ j : Fin p.length, if v ∈ pEdge j then dPath j else 0 := by
    intro v
    have hS_compl : ∀ e, e ∉ S → ω' e = ω e := fun e he => by
      simp only [S, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and,
        not_or, not_exists] at he
      have hnp : ¬ ∃ j : Fin p.length, e = pEdge j := fun ⟨j, hj⟩ => he.2.2 j hj.symm
      have h0 : δ e = 0 := by dsimp only [δ]; simp [he.1, he.2.1, hnp]
      dsimp only [ω']; rw [h0, add_zero]; exact Int.toNat_natCast _
    rw [OneTwoThreePortLem9.wdeg_sub_eq_sum_change G ω ω' S hSG hS_compl v]
    have hcongr : ∑ e ∈ S, (if v ∈ e then (ω' e : ℤ) - (ω e : ℤ) else 0) =
        ∑ e ∈ S, if v ∈ e then δ e else 0 :=
      Finset.sum_congr rfl fun e he => by rw [(hω'_spec e (hSG e he)).2]
    have he1_nm : eStart ∉ insert eEnd (univ.image pEdge) := by
      simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, not_or, not_exists]
      exact ⟨heStart_ne_eEnd, fun j h1 => heStart_ne_pEdge j h1.symm⟩
    have he2_nm : eEnd ∉ univ.image pEdge := by
      simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
      exact fun j h1 => heEnd_ne_pEdge j h1.symm
    rw [hcongr]; dsimp only [S]
    rw [Finset.sum_insert he1_nm, Finset.sum_insert he2_nm,
      Finset.sum_image (fun _ _ _ _ h1 => hpEdge_inj h1), hδ_eStart, hδ_eEnd]
    simp only [hδ_pEdge, add_assoc]
  have hmem_pEdge : ∀ (i : ℕ) (_ : i ≤ p.length) (j : Fin p.length),
      (p.getVert i).1 ∈ pEdge j ↔ j.1 = i ∨ j.1 + 1 = i := by
    intro i hi j; simp only [pEdge, Sym2.mem_iff]
    refine ⟨?_, fun h1 => h1.elim (fun h2 => Or.inl (by rw [h2])) (fun h2 => Or.inr (by rw [h2]))⟩
    rintro (h1 | h1)
    · exact Or.inl (hp.getVert_injOn (by simp [j.2.le]) (by simp [hi]) (Subtype.ext h1.symm))
    · exact Or.inr (hp.getVert_injOn (by simp [Nat.succ_le_of_lt j.2]) (by simp [hi]) (Subtype.ext h1.symm))
  have hv₀_diff : (wdeg G ω' v₀ : ℤ) - (wdeg G ω v₀ : ℤ) = 2 * d₀ := by
    rw [hdiff_v v₀]
    have h0 : ∑ j : Fin p.length, (if v₀ ∈ pEdge j then dPath j else 0) = 0 :=
      Finset.sum_eq_zero fun j _ => by simp [hv₀_notMem_pEdge j]
    have h1 : v₀ ∈ eStart := Sym2.mem_mk_left _ _
    have h2 : v₀ ∈ eEnd := Sym2.mem_mk_left _ _
    rw [h0, if_pos h1, if_pos h2]; ring
  have hoff_cycle : ∀ x : ↥W, x ∉ p.support → wdeg G ω' x.1 = wdeg G ω x.1 := by
    intro x hx; have hd := hdiff_v x.1
    have hx0 : x.1 ≠ v₀ := fun h => by
      have := x.2; rw [h] at this
      rcases Finset.mem_union.mp this with hR | hB
      · exact hv₀_notR hR
      · exact hv₀_notB hB
    have hns : x.1 ∉ eStart := fun hm =>
      (Sym2.mem_iff.mp hm).elim hx0 (fun h1 => hx (Subtype.ext h1 ▸ p.start_mem_support))
    have hne : x.1 ∉ eEnd := fun hm =>
      (Sym2.mem_iff.mp hm).elim hx0 (fun h1 => hx (Subtype.ext h1 ▸ p.end_mem_support))
    have hnp : ∀ j : Fin p.length, x.1 ∉ pEdge j := fun j hm =>
      (Sym2.mem_iff.mp hm).elim (fun h1 => hx (Subtype.ext h1 ▸ p.getVert_mem_support j.1))
        (fun h1 => hx (Subtype.ext h1 ▸ p.getVert_mem_support (j.1 + 1)))
    simp only [hns, hne, hnp, ↓reduceIte, Finset.sum_const_zero, add_zero] at hd; omega
  have hp_vert_diff : ∀ (i : ℕ) (hi : i ≤ p.length),
      (Even i → wdeg G ω' (p.getVert i).1 = wdeg G ω (p.getVert i).1) ∧
      (Odd i → (Even (wdeg G ω' (p.getVert i).1) ↔ Even (wdeg G ω (p.getVert i).1))) := by
    intro i hi; have hd := hdiff_v (p.getVert i).1
    have hp_sum : ∑ j : Fin p.length, (if (p.getVert i).1 ∈ pEdge j then dPath j else 0) =
        (if h0 : 0 < i then dPath ⟨i - 1, by omega⟩ else 0) +
          (if hL : i < p.length then dPath ⟨i, hL⟩ else 0) := by
      have hs1 : ∑ j : Fin p.length, (if (p.getVert i).1 ∈ pEdge j then dPath j else 0) =
          ∑ j : Fin p.length, ((if j.1 + 1 = i then dPath j else 0) +
            (if j.1 = i then dPath j else 0)) := Finset.sum_congr rfl fun j _ => by
        simp only [hmem_pEdge i hi j]
        by_cases ha : j.1 = i <;> by_cases hb : j.1 + 1 = i <;> simp [ha, hb]
      rw [hs1, Finset.sum_add_distrib]; congr 1
      · split_ifs with h0
        · rw [Finset.sum_eq_single ⟨i - 1, by omega⟩]
          · simp [Nat.sub_add_cancel h0]
          · intro ⟨j, hjL⟩ _ hne; exact if_neg fun hm => hne (Fin.ext (by dsimp at hm ⊢; omega))
          · exact fun hm => False.elim (hm (Finset.mem_univ _))
        · exact Finset.sum_eq_zero fun j _ => if_neg fun hm => by omega
      · split_ifs with hL
        · rw [Finset.sum_eq_single ⟨i, hL⟩]
          · simp
          · intro ⟨j, hjL⟩ _ hne; exact if_neg fun hm => hne (Fin.ext hm)
          · exact fun hm => False.elim (hm (Finset.mem_univ _))
        · exact Finset.sum_eq_zero fun j _ => if_neg fun hm => by have := j.2; omega
    rw [hp_sum] at hd; by_cases hi0 : i = 0
    · subst hi0; refine ⟨fun _ => ?_, fun ho => False.elim (Nat.not_odd_zero ho)⟩
      rw [SimpleGraph.Walk.getVert_zero] at hd ⊢
      have h1 : v₁.1 ∈ eStart := Sym2.mem_mk_right _ _
      have h2 : v₁.1 ∉ eEnd := fun hm =>
        (Sym2.mem_iff.mp hm).elim (fun h => hv₀_notB (h ▸ hv₁B)) hv₁_ne_vₖ_val
      simp only [h1, h2, ↓reduceIte, lt_irrefl, ↓reduceDIte, show 0 < p.length by omega,
        add_zero, zero_add] at hd
      dsimp only [dPath, dBlue] at hd; simp only [Even.zero, ↓reduceIte] at hd; omega
    · by_cases hiL : i = p.length
      · subst hiL
        refine ⟨fun _ => ?_, fun ho => False.elim (Nat.not_odd_iff_even.mpr hL_even ho)⟩
        rw [SimpleGraph.Walk.getVert_length] at hd ⊢
        have h1 : vₖ.1 ∉ eStart := fun hm =>
          (Sym2.mem_iff.mp hm).elim (fun h => hv₀_notB (h ▸ hvₖB)) hv₁_ne_vₖ_val.symm
        have h2 : vₖ.1 ∈ eEnd := Sym2.mem_mk_right _ _
        simp only [h1, h2, ↓reduceIte, show 0 < p.length by omega, lt_irrefl, ↓reduceDIte,
          zero_add, add_zero] at hd
        have hne : ¬ Even (p.length - 1) := by obtain ⟨m, hm⟩ := hL_even; rw [Nat.even_iff]; omega
        dsimp only [dPath, dBlue] at hd; simp only [hne, ↓reduceIte,
          show p.length - 1 + 1 = p.length by omega, show p.length ≠ 0 by omega, lt_irrefl,
          ↓reduceDIte] at hd; omega
      · have hi_gt : 0 < i := by omega
        have hi_lt : i < p.length := by omega
        have hpi0 : (p.getVert i).1 ≠ v₀ := fun h => by
          have := (p.getVert i).2; rw [h] at this
          rcases Finset.mem_union.mp this with hR | hB
          · exact hv₀_notR hR
          · exact hv₀_notB hB
        have h1 : (p.getVert i).1 ∉ eStart := fun hm =>
          (Sym2.mem_iff.mp hm).elim hpi0 fun h3 => hi0 <|
            hp.getVert_injOn (by simp [hi]) (by simp)
              (by simpa [SimpleGraph.Walk.getVert_zero] using Subtype.ext h3)
        have h2 : (p.getVert i).1 ∉ eEnd := fun hm =>
          (Sym2.mem_iff.mp hm).elim hpi0 fun h3 => hiL <|
            hp.getVert_injOn (by simp [hi]) (by simp)
              (by simpa [SimpleGraph.Walk.getVert_length] using Subtype.ext h3)
        simp only [h1, h2, ↓reduceIte, hi_gt, hi_lt, ↓reduceDIte, zero_add] at hd
        refine ⟨fun hev => ?_, fun _ => ?_⟩
        · have hne_prev : ¬ Even (i - 1) := by obtain ⟨m, hm⟩ := hev; rw [Nat.even_iff]; omega
          dsimp only [dPath] at hd
          simp only [hne_prev, hev, ↓reduceIte, Nat.sub_add_cancel hi_gt] at hd
          omega
        · rcases hdPath_pm ⟨i - 1, by omega⟩ with h_a | h_a <;>
            rcases hdPath_pm ⟨i, hi_lt⟩ with h_b | h_b <;>
            (rw [h_a, h_b] at hd; simp only [Nat.even_iff]; omega)
  refine hcoloring ω' (fun e he => (hω'_spec e he).1) ?_ ?_ ?_ ?_
  · intro x hxB
    let xW : ↥W := ⟨x, Finset.mem_union_right R hxB⟩
    by_cases hxp : xW ∈ p.support
    · obtain ⟨i, hxi, hi⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hxp
      have hi_ev : Even i :=
        (OneTwoThreePortLem9.getVert_mem_iff_bip hdisj_W hH_bip_sides p hv₁_BW i hi).1.mp
          (hxi.symm ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxB⟩)
      have heq := (hp_vert_diff i hi).1 hi_ev
      rw [hxi] at heq; exact heq.trans (hω_B x hxB)
    · exact (hoff_cycle xW hxp).trans (hω_B x hxB)
  · intro x hxR
    let xW : ↥W := ⟨x, Finset.mem_union_left B hxR⟩
    by_cases hxp : xW ∈ p.support
    · obtain ⟨i, hxi, hi⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hxp
      have hi_odd : Odd i :=
        (OneTwoThreePortLem9.getVert_mem_iff_bip hdisj_W hH_bip_sides p hv₁_BW i hi).2.mp
          (hxi.symm ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxR⟩)
      have hiff := (hp_vert_diff i hi).2 hi_odd
      rw [hxi] at hiff; exact hiff.mpr (hω_R_even x hxR)
    · rw [hoff_cycle xW hxp]; exact hω_R_even x hxR
  · rcases hd₀_pm with h1 | h1 <;> (rw [h1] at hv₀_diff; rw [Nat.even_iff] at hω_v₀_even ⊢; omega)
  · have hu₀_same : wdeg G ω' u₀ = wdeg G ω u₀ := hoff_cycle u₀W hp_avoid
    rw [hu₀_same, ← hconf]
    rcases hd₀_pm with h1 | h1 <;> (rw [h1] at hv₀_diff; omega)
