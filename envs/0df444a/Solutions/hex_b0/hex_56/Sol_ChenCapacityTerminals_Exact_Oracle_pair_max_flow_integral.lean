-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.Oracle.pair_max_flow_integral
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T10:15:52.459448+00:00
-- url     : https://prove2.me/submissions/394f518e-c097-43e6-8811-367c861e1d59

import Theorems.hex_95.hex_b4.Thm_FlowsNetworks_MaxFlow_max_flow_min_cut
import Theorems.hex_31.hex_fd.Thm_FlowsNetworks_MaxFlow_integrity_theorem
import Definitions.hex_ba.hex_c3.Def_ChenCapacityTerminals_Exact_Specifications

set_option autoImplicit false

open ChenCapacityTerminals.Exact

namespace CCTPairInt

open Finset

/-- weights are nonnegative on a valid network -/
lemma weight_nonneg (G : Network) (hV : G.Valid) (A C : Finset ℕ) : 0 ≤ weight G A C := by
  unfold weight
  apply List.sum_nonneg
  intro x hx
  rw [List.mem_map] at hx
  obtain ⟨e, he, rfl⟩ := hx
  split_ifs
  · exact (hV e he).2.2
  · exact le_refl 0

/-- the pair-aggregated flow network on the vertex subtype -/
noncomputable def flowNet (G : Network) (hV : G.Valid) :
    FlowsNetworks.MaxFlow.Network G.vertices where
  arcs := univ.filter fun p => p.1 ≠ p.2
  loopless := fun p hp => (mem_filter.mp hp).2
  cap := fun u v => weight G {u.1} {v.1}
  cap_nonneg := fun _ _ => weight_nonneg G hV _ _

/-- list-level cut identity -/
lemma list_bridge (V : Finset ℕ) (X : Finset V) (l : List Arc)
    (hl : ∀ e ∈ l, e.tail ∈ V ∧ e.head ∈ V ∧ e.tail ≠ e.head) :
    ((univ.filter fun p : V × V => p.1 ≠ p.2).filter fun p => p.1 ∈ Xᶜ ∧ p.2 ∈ X).sum
        (fun p => (l.map fun e => if e.tail ∈ ({p.1.1} : Finset ℕ) ∧ e.head ∈ ({p.2.1} : Finset ℕ)
          then e.capacity else 0).sum) =
      (l.map fun e => if e.tail ∈ V \ X.map (Function.Embedding.subtype _) ∧
          e.head ∈ X.map (Function.Embedding.subtype _) then e.capacity else 0).sum := by
  induction l with
  | nil => simp
  | cons e l ih =>
    simp only [List.map_cons, List.sum_cons, sum_add_distrib]
    rw [ih (fun e' he' => hl e' (List.mem_cons_of_mem _ he'))]
    congr 1
    obtain ⟨htV, hhV, hne⟩ := hl e (List.mem_cons_self ..)
    let p0 : V × V := (⟨e.tail, htV⟩, ⟨e.head, hhV⟩)
    have hcond : ∀ p : V × V, (e.tail ∈ ({p.1.1} : Finset ℕ) ∧ e.head ∈ ({p.2.1} : Finset ℕ)) ↔
        p0 = p := by
      intro p
      simp only [mem_singleton, p0, Prod.ext_iff, Subtype.ext_iff]
    simp_rw [hcond]
    rw [sum_ite_eq]
    apply if_congr _ rfl rfl
    simp only [mem_filter, mem_univ, true_and, mem_compl, mem_sdiff, mem_map,
      Function.Embedding.subtype_apply, p0]
    constructor
    · rintro ⟨-, h1, h2⟩
      refine ⟨⟨htV, ?_⟩, ⟨_, h2, rfl⟩⟩
      rintro ⟨x, hx, hxe⟩
      apply h1
      have : x = ⟨e.tail, htV⟩ := Subtype.ext hxe
      rwa [← this]
    · rintro ⟨⟨-, h1⟩, ⟨x, hx, hxe⟩⟩
      refine ⟨fun h => hne (congrArg Subtype.val h), fun h => h1 ⟨_, h, rfl⟩, ?_⟩
      have : x = ⟨e.head, hhV⟩ := Subtype.ext hxe
      rwa [← this]

lemma cut_bridge (G : Network) (hV : G.Valid) (hloop : ∀ e ∈ G.arcs, e.tail ≠ e.head)
    (X : Finset G.vertices) :
    FlowsNetworks.MaxFlow.arcSum (flowNet G hV) (flowNet G hV).cap Xᶜ X =
      cut G (X.map (Function.Embedding.subtype _)) := by
  unfold FlowsNetworks.MaxFlow.arcSum FlowsNetworks.MaxFlow.arcsBetween cut weight
  simp only [flowNet]
  exact list_bridge G.vertices X G.arcs
    (fun e he => ⟨(hV e he).1, (hV e he).2.1, hloop e he⟩)


lemma weight_diag (G : Network) (hloop : ∀ e ∈ G.arcs, e.tail ≠ e.head) (v : ℕ) :
    weight G {v} {v} = 0 := by
  unfold weight
  apply List.sum_eq_zero
  intro x hx
  rw [List.mem_map] at hx
  obtain ⟨e, he, rfl⟩ := hx
  rw [if_neg]
  rintro ⟨h1, h2⟩
  rw [mem_singleton] at h1 h2
  exact hloop e he (h1.trans h2.symm)


lemma net_eq (G : Network) (hV : G.Valid) (g' : G.vertices → G.vertices → ℝ)
    (hsupp : FlowsNetworks.MaxFlow.SupportedOnArcs (flowNet G hV) g') (w : G.vertices) :
    -FlowsNetworks.MaxFlow.netFlowOut (flowNet G hV) g' w =
      (univ.sum fun u => g' u w) - univ.sum fun u => g' w u := by
  classical
  have hfull : ∀ P : G.vertices × G.vertices → Prop, [DecidablePred P] →
      (((flowNet G hV).arcs.filter P).sum fun p => g' p.1 p.2) =
        (univ.filter P).sum fun p => g' p.1 p.2 := by
    intro P _
    apply sum_subset
    · intro p hp
      simp only [mem_filter, mem_univ, true_and] at hp ⊢
      exact hp.2
    · intro p hp hpn
      apply hsupp
      intro hpa
      exact hpn (mem_filter.mpr ⟨hpa, (mem_filter.mp hp).2⟩)
  unfold FlowsNetworks.MaxFlow.netFlowOut
  rw [hfull, hfull, sum_filter, sum_filter, Fintype.sum_prod_type, Fintype.sum_prod_type]
  have h1 : (univ.sum fun x : G.vertices => univ.sum fun y : G.vertices =>
      if (x, y).2 = w then g' (x, y).1 (x, y).2 else 0) = univ.sum fun u => g' u w := by
    apply sum_congr rfl
    intro u _
    simp
  have h2 : (univ.sum fun x : G.vertices => univ.sum fun y : G.vertices =>
      if (x, y).1 = w then g' (x, y).1 (x, y).2 else 0) = univ.sum fun u => g' w u := by
    simp
  rw [h1, h2]
  ring

lemma list_int_sum (A C : Finset ℕ) (l : List Arc) (hl : ∀ e ∈ l, ∃ n : ℤ, e.capacity = n) :
    ∃ n : ℤ, (l.map fun e => if e.tail ∈ A ∧ e.head ∈ C then e.capacity else 0).sum = n := by
  induction l with
  | nil => exact ⟨0, by simp⟩
  | cons e l ih =>
    obtain ⟨m, hm⟩ := ih (fun e' he' => hl e' (List.mem_cons_of_mem _ he'))
    obtain ⟨k, hk⟩ := hl e (List.mem_cons_self ..)
    simp only [List.map_cons, List.sum_cons, hm]
    split_ifs
    · exact ⟨k + m, by rw [hk]; push_cast; ring⟩
    · exact ⟨m, by simp⟩

end CCTPairInt

open Finset

open CCTPairInt in
theorem solution (G : Network) (hV : G.Valid) (hloop : ∀ e ∈ G.arcs, e.tail ≠ e.head)
    (hZ : ∀ e ∈ G.arcs, ∃ n : ℤ, e.capacity = n)
    (r t : ℕ) (hr : r ∈ G.vertices) (ht : t ∈ G.vertices) (hrt : r ≠ t) :
    ∃ (val : ℝ) (g : ℕ → ℕ → ℝ) (X : Finset ℕ),
      -- g is an integral r-to-t flow bounded by the pair capacities ...
      (∀ u v, ∃ n : ℤ, g u v = n) ∧
      (∀ u v, 0 ≤ g u v ∧ g u v ≤ weight G {u} {v}) ∧
      (∀ v ∈ G.vertices, v ≠ r → v ≠ t →
        (G.vertices.sum fun u => g u v) - (G.vertices.sum fun w => g v w) = 0) ∧
      -- ... of value val delivered at t ...
      (G.vertices.sum fun u => g u t) - (G.vertices.sum fun w => g t w) = val ∧
      -- ... and val is the cut value of an r-to-t sink side X, the least such value
      PairSide G r t X ∧ cut G X = val ∧
      ∀ Y : Finset ℕ, PairSide G r t Y → val ≤ cut G Y := by
  classical
  set F := flowNet G hV
  let s' : G.vertices := ⟨r, hr⟩
  let t' : G.vertices := ⟨t, ht⟩
  have hst : s' ≠ t' := fun h => hrt (congrArg Subtype.val h)
  obtain ⟨v, ⟨⟨f0, hf0⟩, -⟩, ⟨⟨Z, hsZ, htZ, hvZ⟩, hleast⟩⟩ :=
    FlowsNetworks.MaxFlow.max_flow_min_cut F s' t' hst
  have hcZ : ∀ p ∈ F.arcs, ∃ n : ℤ, F.cap p.1 p.2 = n := fun p _ =>
    list_int_sum {p.1.1} {p.2.1} G.arcs hZ
  obtain ⟨f, ⟨vf, hf, hfmax⟩, hfZ⟩ := FlowsNetworks.MaxFlow.integrity_theorem F s' t' hst hcZ
  have hvf : vf = v := by
    have h1 : v ≤ vf := hfmax f0 v hf0
    obtain ⟨⟨-, hgreat⟩⟩ := (FlowsNetworks.MaxFlow.max_flow_min_cut F s' t' hst).choose_spec
    have h2 := (FlowsNetworks.MaxFlow.max_flow_min_cut F s' t' hst).choose_spec.1.2 ⟨f, hf⟩
    have h3 := (FlowsNetworks.MaxFlow.max_flow_min_cut F s' t' hst).choose_spec.2.2
      ⟨Z, hsZ, htZ, hvZ⟩
    have h4 := (FlowsNetworks.MaxFlow.max_flow_min_cut F s' t' hst).choose_spec.1.1
    obtain ⟨f1, hf1⟩ := h4
    have h5 := hleast ⟨_, (FlowsNetworks.MaxFlow.max_flow_min_cut F s' t' hst).choose_spec.2.1.choose_spec.1,
      (FlowsNetworks.MaxFlow.max_flow_min_cut F s' t' hst).choose_spec.2.1.choose_spec.2.1,
      (FlowsNetworks.MaxFlow.max_flow_min_cut F s' t' hst).choose_spec.2.1.choose_spec.2.2⟩
    have h6 := hfmax f1 _ hf1
    linarith
  subst hvf
  obtain ⟨hsupp, hnn, hle, hcons⟩ := hf
  obtain ⟨-, hct, hcx⟩ := hcons
  have hcutZ : ∀ Z : Finset G.vertices, FlowsNetworks.MaxFlow.cutCapacity F Z =
      cut G ((Zᶜ).map (Function.Embedding.subtype _)) := by
    intro Z
    rw [← cut_bridge G hV hloop, compl_compl]
    rfl
  let g : ℕ → ℕ → ℝ := fun u w =>
    if h : u ∈ G.vertices ∧ w ∈ G.vertices then f ⟨u, h.1⟩ ⟨w, h.2⟩ else 0
  have hcol : ∀ w : G.vertices, (G.vertices.sum fun u => g u w.1) = univ.sum fun u => f u w := by
    intro w
    rw [← sum_coe_sort G.vertices]
    apply sum_congr rfl
    intro u _
    simp only [g, dif_pos (And.intro u.2 w.2)]
  have hrow : ∀ w : G.vertices, (G.vertices.sum fun u => g w.1 u) = univ.sum fun u => f w u := by
    intro w
    rw [← sum_coe_sort G.vertices]
    apply sum_congr rfl
    intro u _
    simp only [g, dif_pos (And.intro w.2 u.2)]
  refine ⟨vf, g, (Zᶜ).map (Function.Embedding.subtype _), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u w
    by_cases h : u ∈ G.vertices ∧ w ∈ G.vertices
    · simp only [g, dif_pos h]
      by_cases huv : (⟨u, h.1⟩ : G.vertices) = ⟨w, h.2⟩
      · have : ((⟨u, h.1⟩ : G.vertices), (⟨w, h.2⟩ : G.vertices)) ∉ F.arcs := by
          simp [F, flowNet, huv]
        rw [hsupp _ _ this]
        exact ⟨0, by simp⟩
      · have : ((⟨u, h.1⟩ : G.vertices), (⟨w, h.2⟩ : G.vertices)) ∈ F.arcs := by
          simp [F, flowNet, huv]
        exact hfZ _ this
    · simp only [g, dif_neg h]
      exact ⟨0, by simp⟩
  · intro u w
    by_cases h : u ∈ G.vertices ∧ w ∈ G.vertices
    · simp only [g, dif_pos h]
      by_cases huv : (⟨u, h.1⟩ : G.vertices) = ⟨w, h.2⟩
      · have : ((⟨u, h.1⟩ : G.vertices), (⟨w, h.2⟩ : G.vertices)) ∉ F.arcs := by
          simp [F, flowNet, huv]
        rw [hsupp _ _ this]
        exact ⟨le_refl 0, weight_nonneg G hV _ _⟩
      · have : ((⟨u, h.1⟩ : G.vertices), (⟨w, h.2⟩ : G.vertices)) ∈ F.arcs := by
          simp [F, flowNet, huv]
        exact ⟨hnn _ this, hle _ this⟩
    · simp only [g, dif_neg h]
      exact ⟨le_refl 0, weight_nonneg G hV _ _⟩
  · intro w hw hwr hwt
    have h0 := hcx ⟨w, hw⟩ (fun h => hwr (congrArg Subtype.val h)) (fun h => hwt (congrArg Subtype.val h))
    have := net_eq G hV f hsupp ⟨w, hw⟩
    rw [h0] at this
    rw [hcol ⟨w, hw⟩, hrow ⟨w, hw⟩]
    linarith
  · have := net_eq G hV f hsupp t'
    rw [hct] at this
    rw [hcol t', hrow t']
    linarith
  · refine ⟨⟨fun x hx => ?_, ⟨t, ?_⟩, ?_⟩, ?_⟩
    · rw [mem_map] at hx
      obtain ⟨y, -, rfl⟩ := hx
      exact y.2
    · rw [mem_map]
      exact ⟨t', mem_compl.mpr htZ, rfl⟩
    · rw [mem_map]
      rintro ⟨y, hy, hyr⟩
      have : y = s' := Subtype.ext hyr
      rw [this, mem_compl] at hy
      exact hy hsZ
    · rw [mem_map]
      exact ⟨t', mem_compl.mpr htZ, rfl⟩
  · rw [← hcutZ, hvZ]
  · rintro Y ⟨⟨hYV, -, hrY⟩, htY⟩
    have hmem : (⟨r, hr⟩ : G.vertices) ∈ (Y.subtype (· ∈ G.vertices))ᶜ := by
      rw [mem_compl, mem_subtype]
      exact hrY
    have htmem : (⟨t, ht⟩ : G.vertices) ∉ (Y.subtype (· ∈ G.vertices))ᶜ := by
      rw [mem_compl, not_not, mem_subtype]
      exact htY
    have := hleast ⟨_, hmem, htmem, rfl⟩
    rw [hcutZ, compl_compl, subtype_map_of_mem hYV] at this
    exact this
