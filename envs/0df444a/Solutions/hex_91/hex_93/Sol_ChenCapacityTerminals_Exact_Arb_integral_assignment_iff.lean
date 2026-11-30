-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.Arb.integral_assignment_iff
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T05:43:35.68782+00:00
-- url     : https://prove2.me/submissions/1bbe0dc2-62b0-49d4-98fd-2d17c1bafbd8

import Theorems.hex_9a.hex_e3.Thm_ChenCapacityTerminals_Exact_Cert_demand_feasibility_integral

set_option autoImplicit false

open Finset FlowsNetworks.MaxFlow

namespace CCTAssignZ

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- arcs of the assignment network: root → every vertex, and each endpoint of e → edge-node e -/
def arcsA (x y : E → V) : Finset (Option (V ⊕ E) × Option (V ⊕ E)) :=
  univ.image (fun v => ((none : Option (V ⊕ E)), some (Sum.inl v))) ∪
    univ.image (fun e => (some (Sum.inl (x e)), some (Sum.inr e))) ∪
    univ.image (fun e => (some (Sum.inl (y e)), some (Sum.inr e)))

lemma mem_arcsA (x y : E → V) (a b : Option (V ⊕ E)) :
    (a, b) ∈ arcsA x y ↔
      (a = none ∧ ∃ v, b = some (Sum.inl v)) ∨
      (∃ e, b = some (Sum.inr e) ∧ (a = some (Sum.inl (x e)) ∨ a = some (Sum.inl (y e)))) := by
  simp only [arcsA, mem_union, mem_image, mem_univ, true_and, Prod.mk.injEq]
  constructor
  · rintro ((⟨v, h1, h2⟩ | ⟨e, h1, h2⟩) | ⟨e, h1, h2⟩)
    · exact Or.inl ⟨h1.symm, v, h2.symm⟩
    · exact Or.inr ⟨e, h2.symm, Or.inl h1.symm⟩
    · exact Or.inr ⟨e, h2.symm, Or.inr h1.symm⟩
  · rintro (⟨rfl, v, rfl⟩ | ⟨e, rfl, rfl | rfl⟩)
    · exact Or.inl (Or.inl ⟨v, rfl, rfl⟩)
    · exact Or.inl (Or.inr ⟨e, rfl, rfl⟩)
    · exact Or.inr ⟨e, rfl, rfl⟩

def capA (q K : ℝ) : Option (V ⊕ E) → Option (V ⊕ E) → ℝ
  | none, some (Sum.inl _) => q
  | some (Sum.inl _), some (Sum.inr _) => K
  | _, _ => 0

def wA (c : E → ℝ) : Option (V ⊕ E) → ℝ
  | some (Sum.inr e) => c e
  | _ => 0

def netA (x y : E → V) (q K : ℝ) (hq : 0 ≤ q) (hK : 0 ≤ K) : Network (Option (V ⊕ E)) where
  arcs := arcsA x y
  loopless := by
    rintro ⟨a, b⟩ hp
    rw [mem_arcsA] at hp
    rcases hp with ⟨rfl, v, rfl⟩ | ⟨e, rfl, rfl | rfl⟩ <;> simp
  cap := capA q K
  cap_nonneg := by
    rintro ⟨a, b⟩ hp
    rw [mem_arcsA] at hp
    rcases hp with ⟨rfl, v, rfl⟩ | ⟨e, rfl, rfl | rfl⟩
    · exact hq
    · exact hK
    · exact hK

lemma sum_wA (c : E → ℝ) (X : Finset (Option (V ⊕ E))) :
    X.sum (wA c) = (univ.filter fun e => (some (Sum.inr e) : Option (V ⊕ E)) ∈ X).sum c := by
  rw [← sum_filter_add_sum_filter_not X (fun n => ∃ e, n = some (Sum.inr e))]
  have h0 : (X.filter fun n => ¬ ∃ e, n = some (Sum.inr e)).sum (wA c) = 0 := by
    apply sum_eq_zero
    intro n hn
    rw [mem_filter] at hn
    rcases n with _ | (v | e)
    · rfl
    · rfl
    · exact absurd ⟨e, rfl⟩ hn.2
  rw [h0, add_zero]
  have himg : X.filter (fun n => ∃ e, n = some (Sum.inr e)) =
      (univ.filter fun e => (some (Sum.inr e) : Option (V ⊕ E)) ∈ X).image
        (fun e => (some (Sum.inr e) : Option (V ⊕ E))) := by
    ext n
    simp only [mem_filter, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨hn, e, rfl⟩; exact ⟨e, hn, rfl⟩
    · rintro ⟨e, he, rfl⟩; exact ⟨he, e, rfl⟩
  rw [himg, sum_image]
  · rfl
  · intro e _ f _ h; simpa using h

end CCTAssignZ

open CCTAssignZ in
theorem solution {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (x y : E → V) (c : E → ℝ) (hc : ∀ e, 0 ≤ c e) (q : ℝ) (hq : 0 ≤ q)
    (hcZ : ∀ e, ∃ n : ℤ, c e = n) (hqZ : ∃ n : ℤ, q = n) :
    -- with integral weights and threshold, each edge's weight can be split into integral shares
    -- (a e to x e, c e - a e to y e) with every vertex assigned at most q ...
    (∃ a : E → ℝ, (∀ e, 0 ≤ a e ∧ a e ≤ c e ∧ ∃ n : ℤ, a e = n) ∧
      ∀ v, (univ.filter fun e => x e = v).sum a +
        (univ.filter fun e => y e = v).sum (fun e => c e - a e) ≤ q) ↔
    -- ... iff every vertex set U carries at most q |U| of internal weight
    ∀ U : Finset V, (univ.filter fun e => x e ∈ U ∧ y e ∈ U).sum c ≤ q * U.card := by
  constructor
  · rintro ⟨a, ha', hload⟩ U
    have ha : ∀ e, 0 ≤ a e ∧ a e ≤ c e := fun e => ⟨(ha' e).1, (ha' e).2.1⟩
    have h1 : (U.sum fun v => (univ.filter fun e => x e = v).sum a) =
        (univ.filter fun e => x e ∈ U).sum a := sum_fiberwise_eq_sum_filter _ _ _ _
    have h2 : (U.sum fun v => (univ.filter fun e => y e = v).sum (fun e => c e - a e)) =
        (univ.filter fun e => y e ∈ U).sum (fun e => c e - a e) := sum_fiberwise_eq_sum_filter _ _ _ _
    have hsumU : (U.sum fun v => (univ.filter fun e => x e = v).sum a +
        (univ.filter fun e => y e = v).sum (fun e => c e - a e)) ≤ q * U.card := by
      calc _ ≤ U.sum fun _ => q := sum_le_sum fun v _ => hload v
        _ = q * U.card := by rw [sum_const, nsmul_eq_mul, mul_comm]
    rw [sum_add_distrib, h1, h2] at hsumU
    have hxa : ((univ.filter fun e => x e ∈ U ∧ y e ∈ U).sum a) ≤ (univ.filter fun e => x e ∈ U).sum a :=
      sum_le_sum_of_subset_of_nonneg (fun e he => by
        simp only [mem_filter, mem_univ, true_and] at he ⊢; exact he.1) (fun e _ _ => (ha e).1)
    have hyb : ((univ.filter fun e => x e ∈ U ∧ y e ∈ U).sum fun e => c e - a e) ≤
        (univ.filter fun e => y e ∈ U).sum (fun e => c e - a e) :=
      sum_le_sum_of_subset_of_nonneg (fun e he => by
        simp only [mem_filter, mem_univ, true_and] at he ⊢; exact he.2)
        (fun e _ _ => by linarith [(ha e).2])
    have hsplit : ((univ.filter fun e => x e ∈ U ∧ y e ∈ U).sum c) =
        (univ.filter fun e => x e ∈ U ∧ y e ∈ U).sum a +
          (univ.filter fun e => x e ∈ U ∧ y e ∈ U).sum (fun e => c e - a e) := by
      rw [← sum_add_distrib]; apply sum_congr rfl; intro e _; ring
    linarith
  · intro hU
    set K : ℝ := univ.sum c with hKdef
    have hK : 0 ≤ K := sum_nonneg fun e _ => hc e
    set G := netA x y q K hq hK with hGdef
    have hcapnn : ∀ p ∈ G.arcs, 0 ≤ G.cap p.1 p.2 := G.cap_nonneg
    -- the cut condition of the demand theorem
    have hcut : ∀ X : Finset (Option (V ⊕ E)), Disjoint X {none} →
        X.sum (wA c) ≤ arcSum G G.cap Xᶜ X := by
      intro X hX
      have hnone : (none : Option (V ⊕ E)) ∉ X := fun h =>
        disjoint_left.mp hX h (mem_singleton_self _)
      rw [sum_wA]
      set F := univ.filter fun e => (some (Sum.inr e) : Option (V ⊕ E)) ∈ X with hF
      set U := univ.filter fun v => (some (Sum.inl v) : Option (V ⊕ E)) ∈ X with hUdef
      unfold arcSum arcsBetween
      have hnn : ∀ p ∈ G.arcs.filter (fun p => p.1 ∈ Xᶜ ∧ p.2 ∈ X), 0 ≤ G.cap p.1 p.2 :=
        fun p hp => hcapnn p (mem_filter.mp hp).1
      have hFK : F.sum c ≤ K := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun e _ _ => hc e)
      by_cases hA : ∃ e ∈ F, x e ∉ U ∨ y e ∉ U
      · obtain ⟨e, heF, hxy⟩ := hA
        have heX : (some (Sum.inr e) : Option (V ⊕ E)) ∈ X := (mem_filter.mp heF).2
        obtain ⟨u, hu, huU⟩ : ∃ u, (u = x e ∨ u = y e) ∧ u ∉ U := by
          rcases hxy with h | h
          · exact ⟨x e, Or.inl rfl, h⟩
          · exact ⟨y e, Or.inr rfl, h⟩
        have huX : (some (Sum.inl u) : Option (V ⊕ E)) ∉ X := by
          intro h; exact huU (mem_filter.mpr ⟨mem_univ _, h⟩)
        have hmem : ((some (Sum.inl u) : Option (V ⊕ E)), (some (Sum.inr e) : Option (V ⊕ E))) ∈
            G.arcs.filter (fun p => p.1 ∈ Xᶜ ∧ p.2 ∈ X) := by
          rw [mem_filter]
          refine ⟨?_, by simpa using huX, heX⟩
          show _ ∈ arcsA x y
          rw [mem_arcsA]
          rcases hu with rfl | rfl
          · exact Or.inr ⟨e, rfl, Or.inl rfl⟩
          · exact Or.inr ⟨e, rfl, Or.inr rfl⟩
        have := single_le_sum hnn hmem
        have hcapK : G.cap (some (Sum.inl u)) (some (Sum.inr e)) = K := rfl
        simp only [hcapK] at this
        linarith
      · push Not at hA
        have hFsub : F ⊆ univ.filter fun e => x e ∈ U ∧ y e ∈ U := by
          intro e he
          rw [mem_filter]; exact ⟨mem_univ _, hA e he⟩
        have h1 : F.sum c ≤ q * U.card :=
          le_trans (sum_le_sum_of_subset_of_nonneg hFsub (fun e _ _ => hc e)) (hU U)
        set T := U.image (fun v => ((none : Option (V ⊕ E)), (some (Sum.inl v) : Option (V ⊕ E))))
          with hT
        have hTsub : T ⊆ G.arcs.filter (fun p => p.1 ∈ Xᶜ ∧ p.2 ∈ X) := by
          intro p hp
          rw [hT, mem_image] at hp
          obtain ⟨v, hv, rfl⟩ := hp
          rw [mem_filter]
          refine ⟨?_, by simpa using hnone, (mem_filter.mp hv).2⟩
          show _ ∈ arcsA x y
          rw [mem_arcsA]; exact Or.inl ⟨rfl, v, rfl⟩
        have hTsum : (T.sum fun p => G.cap p.1 p.2) = q * U.card := by
          rw [hT, sum_image]
          · show (U.sum fun _ => q) = _
            rw [sum_const, nsmul_eq_mul, mul_comm]
          · intro v _ w _ h; simpa using h
        have := sum_le_sum_of_subset_of_nonneg hTsub (fun p hp _ => hnn p hp)
        linarith
    have hcapZ : ∀ p ∈ G.arcs, ∃ n : ℤ, G.cap p.1 p.2 = n := by
      rintro ⟨a, b⟩ hp
      have hp' : (a, b) ∈ arcsA x y := hp
      rw [mem_arcsA] at hp'
      rcases hp' with ⟨rfl, v, rfl⟩ | ⟨e, rfl, rfl | rfl⟩
      · exact hqZ
      · choose C hC using hcZ
        exact ⟨univ.sum C, by show K = _; rw [hKdef, Int.cast_sum]; exact sum_congr rfl fun e _ => hC e⟩
      · choose C hC using hcZ
        exact ⟨univ.sum C, by show K = _; rw [hKdef, Int.cast_sum]; exact sum_congr rfl fun e _ => hC e⟩
    have hwZ : ∀ n : Option (V ⊕ E), ∃ m : ℤ, wA c n = m := by
      intro n
      rcases n with _ | (v | e)
      · exact ⟨0, by simp [wA]⟩
      · exact ⟨0, by simp [wA]⟩
      · exact hcZ e
    obtain ⟨g, hsupp, hbd, hbal, hintg⟩ :=
      ChenCapacityTerminals.Exact.Cert.demand_feasibility_integral G {none} (wA c)
        (fun n => by rcases n with _ | (v | e) <;> simp [wA, hc]) hcut hcapZ hwZ
    -- balance at edge nodes
    have hin_e : ∀ e, G.arcs.filter (fun p => p.2 = some (Sum.inr e)) =
        {((some (Sum.inl (x e)) : Option (V ⊕ E)), (some (Sum.inr e) : Option (V ⊕ E))),
         ((some (Sum.inl (y e)) : Option (V ⊕ E)), (some (Sum.inr e) : Option (V ⊕ E)))} := by
      intro e
      ext ⟨a, b⟩
      simp only [mem_filter, mem_insert, mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨hp, rfl⟩
        have hp' : (a, some (Sum.inr e)) ∈ arcsA x y := hp
        rw [mem_arcsA] at hp'
        rcases hp' with ⟨_, v, h⟩ | ⟨e', h, ha⟩
        · simp at h
        · simp only [Option.some.injEq, Sum.inr.injEq] at h
          subst h
          rcases ha with rfl | rfl
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr ⟨rfl, rfl⟩
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · refine ⟨?_, rfl⟩
          show _ ∈ arcsA x y
          rw [mem_arcsA]; exact Or.inr ⟨e, rfl, Or.inl rfl⟩
        · refine ⟨?_, rfl⟩
          show _ ∈ arcsA x y
          rw [mem_arcsA]; exact Or.inr ⟨e, rfl, Or.inr rfl⟩
    have hout_e : ∀ e, G.arcs.filter (fun p => p.1 = some (Sum.inr e)) = ∅ := by
      intro e
      ext ⟨a, b⟩
      simp only [mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro hp ha
      have hp' : (a, b) ∈ arcsA x y := hp
      rw [mem_arcsA] at hp'
      subst ha
      rcases hp' with ⟨h, _⟩ | ⟨e', _, h | h⟩ <;> simp at h
    have hbal_e : ∀ e, (if x e = y e then g (some (Sum.inl (x e))) (some (Sum.inr e)) else
        g (some (Sum.inl (x e))) (some (Sum.inr e)) + g (some (Sum.inl (y e))) (some (Sum.inr e))) = c e := by
      intro e
      have h := hbal (some (Sum.inr e)) (by simp)
      unfold netFlowOut at h
      rw [hout_e, hin_e, sum_empty] at h
      split_ifs with hxy
      · rw [hxy, insert_eq_of_mem (mem_singleton_self _), sum_singleton] at h
        rw [hxy]; simpa [wA] using h
      · have hne : ((some (Sum.inl (x e)) : Option (V ⊕ E)), (some (Sum.inr e) : Option (V ⊕ E))) ∉
            ({((some (Sum.inl (y e)) : Option (V ⊕ E)), (some (Sum.inr e) : Option (V ⊕ E)))} :
              Finset _) := by
          simpa using hxy
        rw [sum_insert hne, sum_singleton] at h
        simpa [wA] using h
    have hgnn : ∀ e, 0 ≤ g (some (Sum.inl (x e))) (some (Sum.inr e)) ∧
        0 ≤ g (some (Sum.inl (y e))) (some (Sum.inr e)) := by
      intro e
      refine ⟨(hbd (some (Sum.inl (x e)), some (Sum.inr e)) ?_).1,
        (hbd (some (Sum.inl (y e)), some (Sum.inr e)) ?_).1⟩
      · show _ ∈ arcsA x y
        rw [mem_arcsA]; exact Or.inr ⟨e, rfl, Or.inl rfl⟩
      · show _ ∈ arcsA x y
        rw [mem_arcsA]; exact Or.inr ⟨e, rfl, Or.inr rfl⟩
    refine ⟨fun e => g (some (Sum.inl (x e))) (some (Sum.inr e)), fun e => ?_, fun v => ?_⟩
    · have hb := hbal_e e
      have hn := hgnn e
      have hZ : ∃ n : ℤ, g (some (Sum.inl (x e))) (some (Sum.inr e)) = n :=
        hintg (some (Sum.inl (x e)), some (Sum.inr e)) (by
          show _ ∈ arcsA x y
          rw [mem_arcsA]; exact Or.inr ⟨e, rfl, Or.inl rfl⟩)
      split_ifs at hb with hxy
      · exact ⟨hn.1, le_of_eq hb, hZ⟩
      · exact ⟨hn.1, by linarith [hn.2], hZ⟩
    · -- balance at vertex nodes
      have hin_v : G.arcs.filter (fun p => p.2 = some (Sum.inl v)) =
          {((none : Option (V ⊕ E)), (some (Sum.inl v) : Option (V ⊕ E)))} := by
        ext ⟨a, b⟩
        simp only [mem_filter, mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨hp, rfl⟩
          have hp' : (a, some (Sum.inl v)) ∈ arcsA x y := hp
          rw [mem_arcsA] at hp'
          rcases hp' with ⟨rfl, _, _⟩ | ⟨_, h, _⟩
          · exact ⟨rfl, rfl⟩
          · simp at h
        · rintro ⟨rfl, rfl⟩
          refine ⟨?_, rfl⟩
          show _ ∈ arcsA x y
          rw [mem_arcsA]; exact Or.inl ⟨rfl, v, rfl⟩
      have hout_v : G.arcs.filter (fun p => p.1 = some (Sum.inl v)) =
          (univ.filter fun e => x e = v ∨ y e = v).image
            (fun e => ((some (Sum.inl v) : Option (V ⊕ E)), (some (Sum.inr e) : Option (V ⊕ E)))) := by
        ext ⟨a, b⟩
        simp only [mem_filter, mem_image, mem_univ, true_and, Prod.mk.injEq]
        constructor
        · rintro ⟨hp, rfl⟩
          have hp' : (some (Sum.inl v), b) ∈ arcsA x y := hp
          rw [mem_arcsA] at hp'
          rcases hp' with ⟨h, _⟩ | ⟨e, rfl, h | h⟩
          · simp at h
          · simp only [Option.some.injEq, Sum.inl.injEq] at h
            exact ⟨e, Or.inl h.symm, rfl, rfl⟩
          · simp only [Option.some.injEq, Sum.inl.injEq] at h
            exact ⟨e, Or.inr h.symm, rfl, rfl⟩
        · rintro ⟨e, he, rfl, rfl⟩
          refine ⟨?_, rfl⟩
          show _ ∈ arcsA x y
          rw [mem_arcsA]
          rcases he with rfl | rfl
          · exact Or.inr ⟨e, rfl, Or.inl rfl⟩
          · exact Or.inr ⟨e, rfl, Or.inr rfl⟩
      have h := hbal (some (Sum.inl v)) (by simp)
      unfold netFlowOut at h
      rw [hin_v, hout_v, sum_singleton, sum_image (fun e _ f _ h => by simpa using h)] at h
      have hroot : g none (some (Sum.inl v)) ≤ q := by
        have := (hbd ((none : Option (V ⊕ E)), (some (Sum.inl v) : Option (V ⊕ E))) (by
          show _ ∈ arcsA x y
          rw [mem_arcsA]; exact Or.inl ⟨rfl, v, rfl⟩)).2
        simpa [G, netA, capA] using this
      -- the load at v equals the outflow of v
      have hload : (univ.filter fun e => x e = v).sum (fun e => g (some (Sum.inl (x e))) (some (Sum.inr e))) +
          (univ.filter fun e => y e = v).sum
            (fun e => c e - g (some (Sum.inl (x e))) (some (Sum.inr e))) =
          (univ.filter fun e => x e = v ∨ y e = v).sum (fun e => g (some (Sum.inl v)) (some (Sum.inr e))) := by
        rw [sum_filter, sum_filter, sum_filter, ← sum_add_distrib]
        apply sum_congr rfl
        intro e _
        have hb := hbal_e e
        by_cases hx : x e = v <;> by_cases hy : y e = v
        · subst hx
          have hxy : x e = y e := hy.symm
          rw [if_pos hxy] at hb
          simp only [if_true, hy, true_or]
          linarith
        · subst hx
          simp only [if_true, hy, if_false, true_or, add_zero]
        · subst hy
          have hxy : ¬ x e = y e := hx
          rw [if_neg hxy] at hb
          simp only [hx, if_false, if_true, or_true, zero_add]
          linarith
        · simp [hx, hy]
      simp only [wA] at h
      rw [hload]
      linarith
