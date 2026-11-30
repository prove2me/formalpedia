-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.Cert.construction_flow_certificate
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T08:29:30.939204+00:00
-- url     : https://prove2.me/submissions/b8ba28bb-b30e-477f-af1c-d4871f532f02

import Theorems.hex_6b.hex_f0.Thm_ChenCapacityTerminals_Exact_terminal_expansion
import Theorems.hex_53.hex_9b.Thm_ChenCapacityTerminals_Exact_Cert_flow_certificate_exists

set_option autoImplicit false

open ChenCapacityTerminals.Exact

namespace CCTCor24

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

end CCTCor24

open Finset

open CCTCor24 in
theorem solution (G : Network) (r d : ℕ) (L : ℚ) (b : ℕ → ℕ) (t : ℕ) (c : Construction)
    (hG : Prepared G r) (hd : 1 ≤ d) (hdn : d ≤ G.vertices.card) (hL : 0 < L) (ht : 1 ≤ t)
    (hc : LegalConstruction G r d L b t c) (hlower : RootLowerBound G r L) :
    -- a flow on ordered vertex pairs, bounded by the coalesced capacity of each pair ...
    ∃ g : ℕ → ℕ → ℝ, (∀ u v, 0 ≤ g u v ∧ g u v ≤ weight G {u} {v}) ∧
      -- ... with which P ∪ {r} jointly deliver L b(v) / (C_d t) to every remaining vertex v
      ∀ v ∈ G.vertices \ (c.terminals G r ((L : ℝ) / (4 * d)) b t ∪ {r}),
        (G.vertices.sum fun u => g u v) - (G.vertices.sum fun w => g v w) =
          (L : ℝ) * b v / ((terminalCoefficient G.vertices.card d : ℝ) * t) := by
  classical
  have hV : G.Valid := hG.1
  have harcs := hG.2.2.2.1
  have hloop : ∀ e ∈ G.arcs, e.tail ≠ e.head := fun e he => (harcs e he).1
  set T := c.terminals G r ((L : ℝ) / (4 * d)) b t ∪ {r} with hT
  set F := flowNet G hV
  let Src : Finset G.vertices := univ.filter fun v => v.1 ∈ T
  have hCd : (0 : ℝ) < (terminalCoefficient G.vertices.card d : ℝ) := by
    unfold terminalCoefficient; push_cast; positivity
  have htR : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hCt : (0 : ℝ) < (terminalCoefficient G.vertices.card d : ℝ) * t := by positivity
  have hLR : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hexp := (terminal_expansion G r d L b t c hG hd hdn hL ht hc).1
    hlower
  have h2 : ∀ X : Finset G.vertices, Disjoint X Src →
      (L : ℝ) * (X.sum fun v => (b v.1 : ℝ)) ≤
        (terminalCoefficient G.vertices.card d : ℝ) * t * FlowsNetworks.MaxFlow.arcSum F F.cap Xᶜ X := by
    intro X hX
    have hsub : X.map (Function.Embedding.subtype _) ⊆ G.vertices \ T := by
      intro v hv
      rw [mem_map] at hv
      obtain ⟨x, hx, rfl⟩ := hv
      rw [mem_sdiff]
      refine ⟨x.2, fun hxT => disjoint_left.mp hX hx ?_⟩
      simp only [Src, mem_filter, mem_univ, true_and]
      exact hxT
    have h := hexp _ hsub
    rw [cut_bridge G hV hloop X]
    have hm : (mass b (X.map (Function.Embedding.subtype _)) : ℝ) = X.sum fun v => (b v.1 : ℝ) := by
      unfold mass; rw [sum_map]; push_cast; rfl
    rw [hm, le_div_iff₀ hLR] at h
    linarith
  obtain ⟨g', hsupp, hbd, hbal⟩ := Cert.flow_certificate_exists F Src (fun v => b v.1) (L : ℝ)
    (terminalCoefficient G.vertices.card d : ℝ) (t : ℝ) hLR hCt h2
  let g : ℕ → ℕ → ℝ := fun u v =>
    if h : u ∈ G.vertices ∧ v ∈ G.vertices then g' ⟨u, h.1⟩ ⟨v, h.2⟩ else 0
  refine ⟨g, ?_, ?_⟩
  · intro u v
    by_cases h : u ∈ G.vertices ∧ v ∈ G.vertices
    · simp only [g, dif_pos h]
      by_cases huv : (⟨u, h.1⟩ : G.vertices) = ⟨v, h.2⟩
      · have : ((⟨u, h.1⟩ : G.vertices), (⟨v, h.2⟩ : G.vertices)) ∉ F.arcs := by
          simp [F, flowNet, huv]
        rw [hsupp _ _ this]
        exact ⟨le_refl 0, weight_nonneg G hV _ _⟩
      · have : ((⟨u, h.1⟩ : G.vertices), (⟨v, h.2⟩ : G.vertices)) ∈ F.arcs := by
          simp [F, flowNet, huv]
        exact hbd _ this
    · simp only [g, dif_neg h]
      exact ⟨le_refl 0, weight_nonneg G hV _ _⟩
  · intro v hv
    have hvV : v ∈ G.vertices := (mem_sdiff.mp hv).1
    let v' : G.vertices := ⟨v, hvV⟩
    have hv' : v' ∉ Src := by
      simp only [Src, mem_filter, mem_univ, true_and]
      exact (mem_sdiff.mp hv).2
    have hb := hbal v' hv'
    beta_reduce at hb
    -- rewrite both vertex sums as sums over the subtype
    have hin : (G.vertices.sum fun u => g u v) = univ.sum fun u : G.vertices => g' u v' := by
      rw [← sum_coe_sort G.vertices]
      apply sum_congr rfl
      intro u _
      simp only [g, dif_pos (And.intro u.2 hvV)]
      rfl
    have hout : (G.vertices.sum fun w => g v w) = univ.sum fun w : G.vertices => g' v' w := by
      rw [← sum_coe_sort G.vertices]
      apply sum_congr rfl
      intro w _
      simp only [g, dif_pos (And.intro hvV w.2)]
      rfl
    -- arc sums equal full pair sums since g' vanishes off the arcs
    have hfull : ∀ P : G.vertices × G.vertices → Prop, [DecidablePred P] →
        ((F.arcs.filter P).sum fun p => g' p.1 p.2) = (univ.filter P).sum fun p => g' p.1 p.2 := by
      intro P _
      apply sum_subset
      · intro p hp
        simp only [mem_filter, mem_univ, true_and] at hp ⊢
        exact hp.2
      · intro p hp hpn
        apply hsupp
        intro hpa
        exact hpn (mem_filter.mpr ⟨hpa, (mem_filter.mp hp).2⟩)
    have hcol : ∀ w : G.vertices,
        ((univ.filter fun p : G.vertices × G.vertices => p.2 = w).sum fun p => g' p.1 p.2) =
          univ.sum fun u => g' u w := by
      intro w
      rw [sum_filter, Fintype.sum_prod_type]
      apply sum_congr rfl
      intro u _
      rw [sum_ite_eq']
      simp
    have hrow : ∀ w : G.vertices,
        ((univ.filter fun p : G.vertices × G.vertices => p.1 = w).sum fun p => g' p.1 p.2) =
          univ.sum fun u => g' w u := by
      intro w
      rw [sum_filter, Fintype.sum_prod_type]
      simp
    unfold FlowsNetworks.MaxFlow.netFlowOut at hb
    rw [hfull, hfull, hcol, hrow] at hb
    rw [hin, hout]
    linarith
