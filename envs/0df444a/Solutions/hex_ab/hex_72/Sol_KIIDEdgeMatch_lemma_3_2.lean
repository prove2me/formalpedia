-- Prove2me | solution 1 for KIIDEdgeMatch.lemma_3_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T05:26:50.440357+00:00
-- url     : https://prove2.me/submissions/99dc7d97-4afa-4a8d-8dc4-cbeb8b066676

import Mathlib
import Definitions.hex_85.hex_83.Def_KIIDEdgeMatch_Analysis_Notation
import Theorems.hex_db.hex_a1.Thm_KIIDEdgeMatch_lemma_B_1

namespace KIIDEdgeMatch
open Classical
/-! ### Expectations over arrival lists -/
namespace ExpL
set_option linter.unusedSectionVars false
variable {V E : Type*} [Fintype V] [Fintype E] (G : TypeGraph V E)

theorem cardE_pos (G : TypeGraph V E) : 0 < Fintype.card E := by
  have := G.nonempty; exact Fintype.card_pos

theorem expectList_zero (X : List E → ℝ) : G.expectList 0 X = X [] := by
  simp [TypeGraph.expectList, expect]

theorem expectList_succ (k : ℕ) (X : List E → ℝ) :
    G.expectList (k + 1) X =
      (1 / (Fintype.card E : ℝ)) * ∑ e : E, G.expectList k (fun K => X (e :: K)) := by
  unfold TypeGraph.expectList expect
  rw [← (Fin.consEquiv fun _ => E).sum_comp, Fintype.sum_prod_type]
  have : (Fintype.card E : ℝ) ≠ 0 := by exact_mod_cast (cardE_pos G).ne'
  simp only [Fin.consEquiv_apply, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ]
  rw [pow_succ]
  have key : ∀ a : ℝ, a / ((Fintype.card E : ℝ) ^ k * Fintype.card E) =
      1 / (Fintype.card E : ℝ) * (a / (Fintype.card E : ℝ) ^ k) := by
    intro a; field_simp
  rw [← Finset.sum_div]
  exact key _

theorem expectList_const (k : ℕ) (c : ℝ) : G.expectList k (fun _ => c) = c := by
  unfold TypeGraph.expectList expect
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
  have : (Fintype.card E : ℝ) ≠ 0 := by exact_mod_cast (cardE_pos G).ne'
  push_cast
  field_simp

theorem expectList_add (k : ℕ) (X Y : List E → ℝ) :
    G.expectList k (fun K => X K + Y K) = G.expectList k X + G.expectList k Y := by
  unfold TypeGraph.expectList expect; rw [Finset.sum_add_distrib, add_div]

theorem expectList_sub (k : ℕ) (X Y : List E → ℝ) :
    G.expectList k (fun K => X K - Y K) = G.expectList k X - G.expectList k Y := by
  unfold TypeGraph.expectList expect; rw [Finset.sum_sub_distrib, sub_div]

theorem expectList_mul_const (k : ℕ) (c : ℝ) (X : List E → ℝ) :
    G.expectList k (fun K => c * X K) = c * G.expectList k X := by
  unfold TypeGraph.expectList expect; rw [← Finset.mul_sum, mul_div_assoc]

theorem expectList_sum {ι : Type*} (s : Finset ι) (k : ℕ) (X : ι → List E → ℝ) :
    G.expectList k (fun K => ∑ i ∈ s, X i K) = ∑ i ∈ s, G.expectList k (X i) := by
  unfold TypeGraph.expectList expect
  rw [Finset.sum_comm, Finset.sum_div]

theorem expectList_mono (k : ℕ) (X Y : List E → ℝ) (h : ∀ K, K.length = k → X K ≤ Y K) :
    G.expectList k X ≤ G.expectList k Y := by
  unfold TypeGraph.expectList expect
  apply div_le_div_of_nonneg_right (Finset.sum_le_sum fun ω _ => h _ (List.length_ofFn)) (by positivity)

theorem expectList_congr (k : ℕ) (X Y : List E → ℝ) (h : ∀ K, K.length = k → X K = Y K) :
    G.expectList k X = G.expectList k Y :=
  le_antisymm (expectList_mono G k X Y fun K hK => (h K hK).le)
    (expectList_mono G k Y X fun K hK => (h K hK).ge)

theorem expectList_nonneg (k : ℕ) (X : List E → ℝ) (h : ∀ K, K.length = k → 0 ≤ X K) :
    0 ≤ G.expectList k X := by
  have := expectList_mono G k (fun _ => 0) X h
  rwa [expectList_const] at this

theorem expectList_append (r : ℕ) : ∀ (s : ℕ) (F : List E → ℝ),
    G.expectList (r + s) F = G.expectList r (fun K1 => G.expectList s (fun K2 => F (K1 ++ K2))) := by
  induction r with
  | zero => intro s F; simp [expectList_zero]
  | succ r ih =>
    intro s F
    rw [show r + 1 + s = (r + s) + 1 by omega, expectList_succ, expectList_succ]
    congr 1
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [ih]
    rfl

theorem expectList_comm (r s : ℕ) (H : List E → List E → ℝ) :
    G.expectList r (fun K1 => G.expectList s (fun K2 => H K1 K2)) =
      G.expectList s (fun K2 => G.expectList r (fun K1 => H K1 K2)) := by
  unfold TypeGraph.expectList expect
  simp only [Finset.sum_div]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  rw [div_div, div_div, mul_comm ((Fintype.card E : ℝ) ^ s)]

/-- probability that none of the arrivals lies in `T` -/
theorem expectList_avoid (k : ℕ) (T : Finset E) :
    G.expectList k (fun K => if ∀ f ∈ T, f ∉ K then (1 : ℝ) else 0) =
      (((Fintype.card E - T.card : ℕ) : ℝ) / Fintype.card E) ^ k := by
  unfold TypeGraph.expectList expect
  have hiff : ∀ ω : Fin k → E, (∀ f ∈ T, f ∉ List.ofFn ω) ↔ ∀ i, ω i ∉ T := by
    intro ω
    simp only [List.mem_ofFn]
    constructor
    · intro h i hi; exact h _ hi ⟨i, rfl⟩
    · rintro h f hf ⟨i, rfl⟩; exact h i hf
  simp_rw [hiff]
  rw [Finset.sum_boole, div_pow]
  congr 1
  rw [← Fintype.card_subtype]
  rw [Fintype.card_congr (Equiv.subtypePiEquivPi (p := fun _ (e : E) => e ∉ T))]
  rw [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  push_cast
  congr 1
  rw [Fintype.card_subtype, Finset.filter_not, Finset.filter_mem_eq_inter, Finset.univ_inter,
    Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
end ExpL
namespace L32
set_option linter.unusedSectionVars false
variable {V E : Type*} [Fintype V] [Fintype E] (G : TypeGraph V E)

theorem sm_run (M : Finset E) (hM : EdmondsMatching65.Polyhedron.IsMatching G.toGraph M) :
    ∀ (K : List E) (k : ℕ) (S : Finset E), S ⊆ M →
      G.runFrom (fun _ e => e ∈ M) ∅ k K S = S ∪ M.filter (fun e => e ∈ K) := by
  intro K
  induction K with
  | nil => intro k S _; simp [TypeGraph.runFrom]
  | cons e K ih =>
    intro k S hS
    simp only [TypeGraph.runFrom]
    by_cases he : e ∈ M
    · by_cases heS : e ∈ S
      · have hnf : ¬ G.FreeFor ∅ S e := by
          intro hf
          obtain ⟨v, hv⟩ : ∃ v, v ∈ G.ends e := by
            induction G.ends e using Sym2.ind with
            | _ a b => exact ⟨a, Sym2.mem_mk_left a b⟩
          exact (hf v hv).2 ⟨e, heS, hv⟩
        rw [if_neg (fun h => hnf h.2), ih (k + 1) S hS]
        ext x; simp only [Finset.mem_union, Finset.mem_filter, List.mem_cons]
        constructor
        · rintro (h | ⟨h1, h2⟩)
          · exact Or.inl h
          · exact Or.inr ⟨h1, Or.inr h2⟩
        · rintro (h | ⟨h1, rfl | h2⟩)
          · exact Or.inl h
          · exact Or.inl heS
          · exact Or.inr ⟨h1, h2⟩
      · have hfree : G.FreeFor ∅ S e := by
          intro v hv
          refine ⟨Set.notMem_empty v, ?_⟩
          rintro ⟨f, hf, hvf⟩
          have hfe : f ≠ e := fun h => heS (h ▸ hf)
          exact hM f (hS hf) e he hfe v hvf hv
        rw [if_pos ⟨he, hfree⟩, ih (k + 1) (insert e S) (Finset.insert_subset he hS)]
        ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_filter, List.mem_cons]
        constructor
        · rintro ((rfl | h) | ⟨h1, h2⟩)
          · exact Or.inr ⟨he, Or.inl rfl⟩
          · exact Or.inl h
          · exact Or.inr ⟨h1, Or.inr h2⟩
        · rintro (h | ⟨h1, rfl | h2⟩)
          · exact Or.inl (Or.inr h)
          · exact Or.inl (Or.inl rfl)
          · exact Or.inr ⟨h1, h2⟩
    · rw [if_neg (fun h => he h.1), ih (k + 1) S hS]
      ext x; simp only [Finset.mem_union, Finset.mem_filter, List.mem_cons]
      constructor
      · rintro (h | ⟨h1, h2⟩)
        · exact Or.inl h
        · exact Or.inr ⟨h1, Or.inr h2⟩
      · rintro (h | ⟨h1, rfl | h2⟩)
        · exact Or.inl h
        · exact absurd h1 he
        · exact Or.inr ⟨h1, h2⟩

/-- the edges of `M*` sharing a vertex with `e` -/
noncomputable def T (M : Finset E) (e : E) : Finset E :=
  M.filter fun f => ∃ v ∈ G.ends e, v ∈ G.ends f

theorem free_iff (M : Finset E) (e : E) (K1 : List E) :
    (∀ v ∈ G.ends e, v ∉ G.verts (M.filter fun f => f ∈ K1)) ↔ ∀ f ∈ T G M e, f ∉ K1 := by
  constructor
  · intro h f hf hfK
    simp only [T, Finset.mem_filter] at hf
    obtain ⟨hfM, v, hv, hvf⟩ := hf
    exact h v hv ⟨f, Finset.mem_filter.mpr ⟨hfM, hfK⟩, hvf⟩
  · rintro h v hv ⟨f, hf, hvf⟩
    rw [Finset.mem_filter] at hf
    exact h f (by simp only [T, Finset.mem_filter]; exact ⟨hf.1, v, hv, hvf⟩) hf.2

theorem ends_eq (e : E) : ∃ x y, G.ends e = s(x, y) := by
  induction G.ends e using Sym2.ind with
  | _ a b => exact ⟨a, b, rfl⟩

theorem T_card_le_two (M : Finset E) (hM : EdmondsMatching65.Polyhedron.IsMatching G.toGraph M) (e : E) :
    (T G M e).card ≤ 2 := by
  obtain ⟨x, y, hxy⟩ := ends_eq G e
  -- each element of T contains x or y; at most one contains x and at most one contains y
  have hsub : T G M e ⊆ (M.filter fun f => x ∈ G.ends f) ∪ (M.filter fun f => y ∈ G.ends f) := by
    intro f hf
    simp only [T, Finset.mem_filter, hxy, Sym2.mem_iff] at hf
    obtain ⟨hfM, v, rfl | rfl, hv⟩ := hf
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hfM, hv⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hfM, hv⟩)
  have h1 : ∀ z, (M.filter fun f => z ∈ G.ends f).card ≤ 1 := by
    intro z
    rw [Finset.card_le_one]
    intro a ha b hb
    rw [Finset.mem_filter] at ha hb
    by_contra hab
    exact hM a ha.1 b hb.1 hab z ha.2 hb.2
  exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by linarith [h1 x, h1 y]))

theorem T_card_le_one (M : Finset E) (hM : EdmondsMatching65.Polyhedron.IsMatching G.toGraph M) (e : E)
    (he : e ∈ G.Ebar M ∪ M) : (T G M e).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro a ha b hb
  simp only [T, Finset.mem_filter] at ha hb
  obtain ⟨haM, va, hva, hvaa⟩ := ha
  obtain ⟨hbM, vb, hvb, hvbb⟩ := hb
  by_contra hab
  rcases Finset.mem_union.mp he with heb | heM
  · -- some endpoint of `e` is not covered by `M`
    have hnot : ¬ ∀ v ∈ G.ends e, v ∈ G.verts M := by
      intro h
      apply (Finset.mem_sdiff.mp heb).2
      unfold TypeGraph.Ehat TypeGraph.Vhat
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
    push Not at hnot
    obtain ⟨w, hw, hwM⟩ := hnot
    have hva' : va ≠ w := fun h => hwM ⟨a, haM, h ▸ hvaa⟩
    have hvb' : vb ≠ w := fun h => hwM ⟨b, hbM, h ▸ hvbb⟩
    obtain ⟨x, y, hxy⟩ := ends_eq G e
    rw [hxy, Sym2.mem_iff] at hva hvb hw
    have : va = vb := by
      rcases hva with rfl | rfl <;> rcases hvb with rfl | rfl <;> rcases hw with rfl | rfl <;>
        first | rfl | exact absurd rfl hva' | exact absurd rfl hvb'
    exact hM a haM b hbM hab va hvaa (this ▸ hvbb)
  · -- `e ∈ M`: every edge of `M` meeting `e` is `e`
    have hae : a = e := by
      by_contra h; exact hM a haM e heM h va hvaa hva
    have hbe : b = e := by
      by_contra h; exact hM b hbM e heM h vb hvbb hvb
    exact hab (hae.trans hbe.symm)

theorem nu_pos (M : Finset E) (hM : G.IsMaxMatching M) : M.Nonempty := by
  obtain ⟨e⟩ := G.nonempty
  have hm : EdmondsMatching65.Polyhedron.IsMatching G.toGraph {e} := by
    intro a ha b hb hab; simp at ha hb; exact absurd (ha.trans hb.symm) hab
  have := hM.2 {e} hm
  simp only [Finset.sum_const, Finset.card_singleton, nsmul_eq_mul, mul_one, one_smul] at this
  have h1 : 0 < M.card := by exact_mod_cast (lt_of_lt_of_le one_pos this)
  exact Finset.card_pos.mp h1

theorem m_ge_two (M : Finset E) (hM : G.IsMaxMatching M) (e : E) (he : e ∉ M) : 2 ≤ Fintype.card E := by
  obtain ⟨f, hf⟩ := nu_pos G M hM
  have hne : e ≠ f := fun h => he (h ▸ hf)
  have : ({e, f} : Finset E).card = 2 := Finset.card_pair hne
  rw [← this]; exact Finset.card_le_univ _

theorem pow_bound (m t r : ℕ) (ht : t ≤ m) (hm : 0 < m) (c : ℕ) (hc : t ≤ c) (hcm : c ≤ m) :
    (1 - (c : ℝ) / m) ^ r ≤ (((m - t : ℕ) : ℝ) / m) ^ r := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  apply pow_le_pow_left₀
  · rw [sub_nonneg, div_le_one hm']; exact_mod_cast hcm
  · rw [Nat.cast_sub ht, sub_div, div_self hm'.ne']
    have : (t : ℝ) ≤ c := by exact_mod_cast hc
    linarith [div_le_div_of_nonneg_right this hm'.le]

end L32
end KIIDEdgeMatch

open KIIDEdgeMatch Classical in
theorem solution {V E : Type*} [Fintype V] [Fintype E] (G : TypeGraph V E) (M : Finset E)
    (hM : G.IsMaxMatching M) (ρ : ℝ) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) :
    (1 - 2 / (G.m : ℝ)) ^ G.phaseOneRounds ρ *
        G.expectList (G.m - G.phaseOneRounds ρ) (fun K => (G.gHat M K : ℝ)) +
      (1 - 1 / (G.m : ℝ)) ^ G.phaseOneRounds ρ *
        G.expectList (G.m - G.phaseOneRounds ρ) (fun K => (G.gBar M K : ℝ)) ≤
      G.expectList G.m (fun ω => ((G.bsmM2 M ρ ω).card : ℝ)) := by
  set r := G.phaseOneRounds ρ with hr
  set m := G.m with hmdef
  have hmE : m = Fintype.card E := rfl
  have hmpos : 0 < m := ExpL.cardE_pos G
  have hrm : r ≤ m := by
    have h0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    have h1 : (r : ℝ) ≤ ρ * m := Nat.floor_le (by positivity)
    have : (r : ℝ) ≤ m := h1.trans (by nlinarith)
    exact_mod_cast this
  -- probability that `e` survives phase 1
  set p : E → ℝ := fun e => (((m - (L32.T G M e).card : ℕ) : ℝ) / m) ^ r with hp
  have hTm : ∀ e, (L32.T G M e).card ≤ m := fun e => by rw [hmE]; exact Finset.card_le_univ _
  -- split the arrivals into the two phases
  have hsplit : G.expectList m (fun ω => ((G.bsmM2 M ρ ω).card : ℝ)) =
      G.expectList r (fun K1 => G.expectList (m - r) (fun K2 => ((G.bsmM2 M ρ (K1 ++ K2)).card : ℝ))) := by
    have := ExpL.expectList_append G r (m - r) (fun ω => ((G.bsmM2 M ρ ω).card : ℝ))
    rw [← this]; congr 1; omega
  rw [hsplit]
  -- lower bound for every phase-1 realization
  have hstep : ∀ K1 : List E, K1.length = r → ∀ K2 : List E,
      (∑ e ∈ G.greedySet ∅ K2, (if ∀ f ∈ L32.T G M e, f ∉ K1 then (1 : ℝ) else 0)) ≤
        ((G.bsmM2 M ρ (K1 ++ K2)).card : ℝ) := by
    intro K1 hK1 K2
    have hm1 : G.bsmM1 M ρ (K1 ++ K2) = M.filter fun e => e ∈ K1 := by
      unfold TypeGraph.bsmM1
      rw [← hr, List.take_left' hK1, L32.sm_run G M hM.1 K1 1 ∅ (Finset.empty_subset _)]
      simp
    have hm2 : G.bsmM2 M ρ (K1 ++ K2) = G.greedySet (G.verts (M.filter fun e => e ∈ K1)) K2 := by
      unfold TypeGraph.bsmM2
      rw [hm1, ← hr, List.drop_left' hK1]
    rw [hm2]
    have hB1 := lemma_B_1 G K2 (G.verts (M.filter fun e => e ∈ K1))
    have haux : G.auxMatching K2 (G.verts (M.filter fun e => e ∈ K1)) ∅ =
        G.greedySet (G.verts (M.filter fun e => e ∈ K1)) K2 := by
      unfold TypeGraph.auxMatching; simp
    rw [haux] at hB1
    refine le_trans (le_of_eq ?_) (Nat.cast_le.mpr hB1)
    unfold TypeGraph.auxMatching
    rw [Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only [L32.free_iff]
  have hlow : G.expectList r (fun K1 => G.expectList (m - r) (fun K2 =>
        ∑ e ∈ G.greedySet ∅ K2, (if ∀ f ∈ L32.T G M e, f ∉ K1 then (1 : ℝ) else 0))) ≤
      G.expectList r (fun K1 => G.expectList (m - r) (fun K2 => ((G.bsmM2 M ρ (K1 ++ K2)).card : ℝ))) := by
    apply ExpL.expectList_mono
    intro K1 hK1
    apply ExpL.expectList_mono
    intro K2 _
    exact hstep K1 hK1 K2
  refine le_trans ?_ hlow
  rw [ExpL.expectList_comm]
  have hinner : ∀ K2 : List E, G.expectList r (fun K1 =>
      ∑ e ∈ G.greedySet ∅ K2, (if ∀ f ∈ L32.T G M e, f ∉ K1 then (1 : ℝ) else 0)) =
      ∑ e ∈ G.greedySet ∅ K2, p e := by
    intro K2
    rw [ExpL.expectList_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [ExpL.expectList_avoid]; rfl
  simp_rw [hinner]
  rw [← ExpL.expectList_mul_const, ← ExpL.expectList_mul_const, ← ExpL.expectList_add]
  apply ExpL.expectList_mono
  intro K2 _
  -- split the greedy matching into `Ê \ M*` and `Ē ∪ M*`
  set g := G.greedySet ∅ K2
  have hdisj : Disjoint (g ∩ (G.Ehat M \ M)) (g ∩ (G.Ebar M ∪ M)) := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_union, TypeGraph.Ebar,
      Finset.mem_univ, true_and] at h1 h2
    rcases h2.2 with h | h
    · exact h h1.2.1
    · exact h1.2.2 h
  have hunion : g = (g ∩ (G.Ehat M \ M)) ∪ (g ∩ (G.Ebar M ∪ M)) := by
    ext e
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff, TypeGraph.Ebar,
      Finset.mem_univ, true_and]
    tauto
  rw [hunion, Finset.sum_union hdisj]
  unfold TypeGraph.gHat TypeGraph.gBar
  apply add_le_add
  · rw [mul_comm, ← nsmul_eq_mul]
    apply Finset.card_nsmul_le_sum
    intro e he
    simp only [Finset.mem_inter, Finset.mem_sdiff] at he
    have hm2 := L32.m_ge_two G M hM e he.2.2
    exact L32.pow_bound m _ r (hTm e) hmpos 2 (L32.T_card_le_two G M hM.1 e) (by rw [hmE]; exact hm2)
  · rw [mul_comm, ← nsmul_eq_mul]
    apply Finset.card_nsmul_le_sum
    intro e he
    simp only [Finset.mem_inter] at he
    have h1 := L32.T_card_le_one G M hM.1 e he.2
    have := L32.pow_bound m _ r (hTm e) hmpos 1 h1 (by omega)
    simpa using this
