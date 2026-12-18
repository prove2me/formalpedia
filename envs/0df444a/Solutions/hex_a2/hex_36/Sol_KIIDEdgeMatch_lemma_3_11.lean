-- Prove2me | solution 1 for KIIDEdgeMatch.lemma_3_11
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T06:14:37.858939+00:00
-- url     : https://prove2.me/submissions/a2593fbc-bedf-45e1-bf31-ee100f2c2cd2

import Mathlib
import Definitions.hex_85.hex_83.Def_KIIDEdgeMatch_Analysis_Notation
import Theorems.hex_40.hex_2d.Thm_KIIDEdgeMatch_lemma_3_10

universe u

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
namespace LPc

set_option linter.unusedSectionVars false
variable {V E : Type*} [Fintype V] [Fintype E] (G : TypeGraph V E)

theorem exists_mem_ends (e : E) : ∃ v, v ∈ G.ends e := by
  induction G.ends e using Sym2.ind with
  | _ a b => exact ⟨a, Sym2.mem_mk_left a b⟩

/-- `runFrom` keeps a matching a matching. -/
theorem runFrom_matching (allowed : ℕ → E → Prop) (X : Set V) :
    ∀ (K : List E) (k : ℕ) (S : Finset E), EdmondsMatching65.Polyhedron.IsMatching G.toGraph S →
      EdmondsMatching65.Polyhedron.IsMatching G.toGraph (G.runFrom allowed X k K S) := by
  intro K
  induction K with
  | nil => intro k S hS; simpa [TypeGraph.runFrom] using hS
  | cons e K ih =>
    intro k S hS
    simp only [TypeGraph.runFrom]
    apply ih
    split_ifs with h
    · have hfree := h.2
      intro a ha b hb hab v hva hvb
      rw [Finset.mem_insert] at ha hb
      rcases ha with rfl | ha <;> rcases hb with rfl | hb
      · exact hab rfl
      · exact (hfree v hva).2 ⟨b, hb, hvb⟩
      · exact (hfree v hvb).2 ⟨a, ha, hva⟩
      · exact hS a ha b hb hab v hva hvb
    · exact hS

theorem greedy_matching (K : List E) :
    EdmondsMatching65.Polyhedron.IsMatching G.toGraph (G.greedySet ∅ K) :=
  runFrom_matching G _ _ K 1 ∅ (by simp [EdmondsMatching65.Polyhedron.IsMatching])

/-- The finset of vertices covered by `S`. -/
noncomputable def vset (S : Finset E) : Finset V := Finset.univ.filter fun v => v ∈ G.verts S

theorem vset_eq (S : Finset E) : vset G S = S.biUnion fun e => (G.ends e).toFinset := by
  ext v
  simp only [vset, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
    Sym2.mem_toFinset]
  rfl

theorem card_ends (e : E) : (G.ends e).toFinset.card = 2 :=
  Sym2.card_toFinset_of_not_isDiag _ (G.loopless e)

theorem card_vset (S : Finset E) (hS : EdmondsMatching65.Polyhedron.IsMatching G.toGraph S) :
    (vset G S).card = 2 * S.card := by
  rw [vset_eq, Finset.card_biUnion]
  · simp [card_ends, mul_comm]
  · intro a ha b hb hab
    rw [Function.onFun, Finset.disjoint_left]
    intro v hva hvb
    rw [Sym2.mem_toFinset] at hva hvb
    exact hS a ha b hb hab v hva hvb

/-- Double counting: if all endpoints of the edges of `F` lie in `U`, then
`∑_{u ∈ U} ∑_{e ∈ F, u ∈ e} x_e = 2 ∑_{e ∈ F} x_e`. -/
theorem double_count (F : Finset E) (U : Finset V) (hFU : ∀ e ∈ F, ∀ v ∈ G.ends e, v ∈ U)
    (x : E → ℝ) :
    ∑ u ∈ U, ∑ e ∈ F.filter (fun e => u ∈ G.ends e), x e = 2 * ∑ e ∈ F, x e := by
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have : U.filter (fun u => u ∈ G.ends e) = (G.ends e).toFinset := by
    ext v
    simp only [Finset.mem_filter, Sym2.mem_toFinset]
    exact ⟨fun h => h.2, fun h => ⟨hFU e he v h, h⟩⟩
  rw [this, card_ends]; push_cast; ring

/-- Edges touching `W`: `∑_{e meets W} x_e ≤ ∑_{u ∈ W} ∑_{e ∋ u} x_e`. -/
theorem touch_le (W : Finset V) (x : E → ℝ) (hx : ∀ e, 0 ≤ x e) (T : Finset E)
    (hT : ∀ e ∈ T, ∃ v ∈ G.ends e, v ∈ W) :
    ∑ e ∈ T, x e ≤ ∑ u ∈ W, ∑ e ∈ G.incident u, x e := by
  simp only [TypeGraph.incident]
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  calc ∑ e ∈ T, x e ≤ ∑ e : E, (if e ∈ T then x e else 0) := by
        rw [← Finset.sum_filter]; simp
    _ ≤ ∑ e : E, ∑ u ∈ W, if u ∈ G.ends e then x e else 0 := by
        refine Finset.sum_le_sum fun e _ => ?_
        split_ifs with h
        · obtain ⟨v, hv, hvW⟩ := hT e h
          rw [← Finset.sum_filter]
          have hsub : ({v} : Finset V) ⊆ W.filter (fun u => u ∈ G.ends e) := by
            intro u hu; rw [Finset.mem_singleton] at hu; subst hu
            exact Finset.mem_filter.mpr ⟨hvW, hv⟩
          calc x e = ∑ u ∈ ({v} : Finset V), x e := by simp
            _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => hx e)
        · exact Finset.sum_nonneg fun u _ => by split_ifs <;> simp [hx e]

theorem xu_le_one (x : E → ℝ) (hx : G.IsLPFeasible x) (u : V) :
    ∑ e ∈ G.incident u, x e ≤ 1 := by
  have := hx.1 u (G.incident u) le_rfl
  have : 0 < Real.exp (-((G.incident u).card : ℝ)) := Real.exp_pos _
  linarith

noncomputable def aff (a b : ℝ) : ℝ →ᵃ[ℝ] ℝ where
  toFun x := a * x + b
  linear := a • LinearMap.id
  map_vadd' p v := by simp [vadd_eq_add]; ring

theorem aff_apply (a b x : ℝ) : aff a b x = a * x + b := rfl

theorem concave_one_sub_exp_neg : ConcaveOn ℝ Set.univ (fun x : ℝ => 1 - Real.exp (-x)) := by
  have h1 : ConvexOn ℝ Set.univ (fun x : ℝ => Real.exp (-x)) := by
    have := convexOn_exp.comp_affineMap (aff (-1) 0)
    simpa [Function.comp_def, aff_apply] using this
  have h2 := h1.neg
  have h3 := h2.add (concaveOn_const (c := (1 : ℝ)) convex_univ)
  refine h3.congr ?_
  intro x _; simp; ring

/-- Claim 3.4 over a finset: `∑_{u∈U} (1 − e^{−f_u}) ≤ |U|(1 − e^{−(∑ f)/|U|})`. -/
theorem claim34_finset {ι : Type*} (U : Finset ι) (hU : U.Nonempty) (f : ι → ℝ) :
    ∑ u ∈ U, (1 - Real.exp (-f u)) ≤ (U.card : ℝ) * (1 - Real.exp (-((∑ u ∈ U, f u) / U.card))) := by
  have hc : (0 : ℝ) < U.card := by exact_mod_cast hU.card_pos
  have h := concave_one_sub_exp_neg.le_map_sum (t := U) (w := fun _ => 1 / (U.card : ℝ))
    (p := f) (fun _ _ => by positivity) (by rw [Finset.sum_const, nsmul_eq_mul]; field_simp)
    (fun _ _ => Set.mem_univ _)
  simp only [smul_eq_mul] at h
  rw [← Finset.mul_sum, ← Finset.mul_sum] at h
  have h2 : 1 / (U.card : ℝ) * ∑ i ∈ U, f i = (∑ u ∈ U, f u) / U.card := by ring
  rw [h2] at h
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hc] at h
  linarith

/-- The LP value is approached by feasible solutions. -/
theorem exists_near (η : ℝ) (hη : 0 < η) :
    ∃ x : E → ℝ, G.IsLPFeasible x ∧ G.LPstar - η < ∑ e, x e := by
  have hne : {t : ℝ | ∃ x : E → ℝ, G.IsLPFeasible x ∧ t = ∑ e, x e}.Nonempty := by
    refine ⟨0, fun _ => 0, ⟨fun u S _ => ?_, fun e => ⟨le_rfl, zero_le_one⟩⟩, by simp⟩
    simp only [Finset.sum_const_zero, sub_nonneg]
    exact Real.exp_le_one_iff.mpr (by simp)
  obtain ⟨t, ⟨x, hx, rfl⟩, ht⟩ := exists_lt_of_lt_csSup hne (by linarith : G.LPstar - η < G.LPstar)
  exact ⟨x, hx, ht⟩

theorem nu_pos : 1 ≤ G.nu := by
  obtain ⟨e⟩ := G.nonempty
  have hm : EdmondsMatching65.Polyhedron.IsMatching G.toGraph {e} := by
    intro a ha b hb hab; simp at ha hb; subst ha; subst hb; exact absurd rfl hab
  have : ({e} : Finset E).card ≤ G.nu := by
    unfold TypeGraph.nu
    exact Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩)
  simpa using this

theorem card_le_nu (S : Finset E) (hS : EdmondsMatching65.Polyhedron.IsMatching G.toGraph S) :
    S.card ≤ G.nu := by
  unfold TypeGraph.nu
  exact Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS⟩)

/-- With a perfect matching, `|V| = 2ν`. -/
theorem card_V_pm (hPM : G.HasPerfectMatching) : Fintype.card V = 2 * G.nu := by
  obtain ⟨P, hP, hcov⟩ := hPM
  have h1 : vset G P = Finset.univ := by
    ext v; simp [vset, hcov v]
  have h2 := card_vset G P hP
  rw [h1, Finset.card_univ] at h2
  have hle : Fintype.card V ≤ 2 * G.nu := by rw [h2]; have := card_le_nu G P hP; omega
  have hge : 2 * G.nu ≤ Fintype.card V := by
    unfold TypeGraph.nu
    obtain ⟨Q, hQ, hQeq⟩ := Finset.exists_mem_eq_sup
      ((Finset.univ : Finset (Finset E)).filter (EdmondsMatching65.Polyhedron.IsMatching G.toGraph))
      ⟨∅, by simp [EdmondsMatching65.Polyhedron.IsMatching]⟩ Finset.card
    rw [hQeq, ← card_vset G Q (Finset.mem_filter.mp hQ).2]
    exact Finset.card_le_univ _
  omega

end LPc
namespace Comb

set_option linter.unusedSectionVars false
variable {V E : Type*} [Fintype V] [Fintype E] (G : TypeGraph V E)

theorem nu_le_card (M : Finset E) (hM : G.IsMaxMatching M) : G.nu ≤ M.card := by
  unfold TypeGraph.nu
  refine Finset.sup_le fun M' hM' => ?_
  have := hM.2 M' (Finset.mem_filter.mp hM').2
  simpa using this

theorem card_M (M : Finset E) (hM : G.IsMaxMatching M) : M.card = G.nu :=
  le_antisymm (LPc.card_le_nu G M hM.1) (nu_le_card G M hM)

theorem FM_ge (M : Finset E) (hM : G.IsMaxMatching M) (K : List E) :
    (G.nu : ℝ) - 2 * (G.gCount K : ℝ) ≤ ((G.freeEdges K ∩ M).card : ℝ) := by
  set S := G.greedySet ∅ K with hSdef
  have hSm := LPc.greedy_matching G K
  set Mt := LPc.vset G S with hMtdef
  have hMt : Mt.card = 2 * S.card := LPc.card_vset G S hSm
  have h1 := LPc.touch_le G Mt (fun e => if e ∈ M then (1 : ℝ) else 0)
    (fun e => by split_ifs <;> norm_num) (M \ G.freeEdges K) (by
      intro e he
      rw [Finset.mem_sdiff] at he
      simp only [TypeGraph.freeEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he
      have := he.2
      push_neg at this
      obtain ⟨v, hv, hvS⟩ := this
      exact ⟨v, hv, by simp only [hMtdef, LPc.vset, Finset.mem_filter, Finset.mem_univ, true_and]; exact hvS⟩)
  have h2 : ∑ e ∈ M \ G.freeEdges K, (if e ∈ M then (1 : ℝ) else 0) =
      ((M \ G.freeEdges K).card : ℝ) := by
    rw [Finset.sum_congr rfl (fun e he => if_pos (Finset.mem_sdiff.mp he).1)]
    simp
  have h3 : ∀ u ∈ Mt, ∑ e ∈ G.incident u, (if e ∈ M then (1 : ℝ) else 0) ≤ 1 := by
    intro u _
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have : ((G.incident u).filter (fun e => e ∈ M)).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro a ha b hb
      simp only [TypeGraph.incident, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      by_contra hab
      exact hM.1 a ha.2 b hb.2 hab u ha.1 hb.1
    exact_mod_cast this
  have h4 : ∑ u ∈ Mt, ∑ e ∈ G.incident u, (if e ∈ M then (1 : ℝ) else 0) ≤ Mt.card := by
    have := Finset.sum_le_sum h3
    simpa using this
  rw [h2] at h1
  have h5 := Finset.card_sdiff_add_card_inter M (G.freeEdges K)
  have h6 : ((M \ G.freeEdges K).card : ℝ) + ((M ∩ G.freeEdges K).card : ℝ) = M.card := by
    exact_mod_cast h5
  rw [Finset.inter_comm] at h6
  have hMc : (M.card : ℝ) = G.nu := by exact_mod_cast card_M G M hM
  have hMtR : (Mt.card : ℝ) = 2 * (S.card : ℝ) := by exact_mod_cast hMt
  have hg : (G.gCount K : ℝ) = S.card := rfl
  linarith

theorem part (M : Finset E) (e : E) : e ∈ G.Ehat M \ M ↔ e ∉ G.Ebar M ∪ M := by
  simp only [Finset.mem_sdiff, Finset.mem_union, TypeGraph.Ebar, Finset.mem_univ, true_and]
  tauto

theorem g_le_w (M : Finset E) (ρ : ℝ) (hρ : 0 ≤ ρ) (K : List E) :
    (G.gCount K : ℝ) ≤ G.w M ρ K := by
  unfold TypeGraph.w TypeGraph.gHat TypeGraph.gBar TypeGraph.gCount
  set S := G.greedySet ∅ K
  have h1 : S ∩ (G.Ebar M ∪ M) = S \ (G.Ehat M \ M) := by
    ext e
    constructor
    · intro h
      rw [Finset.mem_inter] at h
      rw [Finset.mem_sdiff]
      exact ⟨h.1, fun h' => (part G M e).mp h' h.2⟩
    · intro h
      rw [Finset.mem_sdiff] at h
      rw [Finset.mem_inter]
      refine ⟨h.1, ?_⟩
      by_contra hc
      exact h.2 ((part G M e).mpr hc)
  rw [h1]
  have h2 := Finset.card_sdiff_add_card_inter S (G.Ehat M \ M)
  have h3 : ((S \ (G.Ehat M \ M)).card : ℝ) + ((S ∩ (G.Ehat M \ M)).card : ℝ) = S.card := by
    exact_mod_cast h2
  have he : 1 ≤ Real.exp ρ := Real.one_le_exp hρ
  have h0 : (0 : ℝ) ≤ ((S \ (G.Ehat M \ M)).card : ℝ) := Nat.cast_nonneg _
  nlinarith

theorem notF_le (x : E → ℝ) (hx : G.IsLPFeasible x) (K : List E) :
    ∑ e ∈ Finset.univ \ G.freeEdges K, x e ≤ 2 * (G.gCount K : ℝ) := by
  set S := G.greedySet ∅ K with hSdef
  have hSm := LPc.greedy_matching G K
  set Mt := LPc.vset G S with hMtdef
  have hMt : Mt.card = 2 * S.card := LPc.card_vset G S hSm
  have h1 := LPc.touch_le G Mt x (fun e => (hx.2 e).1) (Finset.univ \ G.freeEdges K) (by
    intro e he
    simp only [TypeGraph.freeEdges, Finset.mem_sdiff, Finset.mem_univ, true_and,
      Finset.mem_filter] at he
    push_neg at he
    obtain ⟨v, hv, hvS⟩ := he
    exact ⟨v, hv, by simp only [hMtdef, LPc.vset, Finset.mem_filter, Finset.mem_univ, true_and]; exact hvS⟩)
  have h2 : ∑ u ∈ Mt, ∑ e ∈ G.incident u, x e ≤ ∑ _u ∈ Mt, (1 : ℝ) :=
    Finset.sum_le_sum fun u _ => LPc.xu_le_one G x hx u
  rw [Finset.sum_const, hMt, nsmul_eq_mul, mul_one] at h2
  push_cast at h2
  have hg : (G.gCount K : ℝ) = S.card := rfl
  linarith

end Comb
namespace Decomp
set_option linter.unusedSectionVars false
variable {V E : Type*} [Fintype V] [Fintype E] (G : TypeGraph V E)

theorem runFrom_append (allowed : ℕ → E → Prop) (X : Set V) :
    ∀ (K1 K2 : List E) (k : ℕ) (S : Finset E),
      G.runFrom allowed X k (K1 ++ K2) S = G.runFrom allowed X (k + K1.length) K2 (G.runFrom allowed X k K1 S) := by
  intro K1
  induction K1 with
  | nil => intro K2 k S; simp [TypeGraph.runFrom]
  | cons e K1 ih =>
    intro K2 k S
    simp only [List.cons_append, TypeGraph.runFrom, List.length_cons]
    rw [ih]
    congr 1; omega

theorem runFrom_congr (allowed allowed' : ℕ → E → Prop) (X : Set V) :
    ∀ (K : List E) (k : ℕ) (S : Finset E), (∀ j < K.length, ∀ e, allowed (k + j) e ↔ allowed' (k + j) e) →
      G.runFrom allowed X k K S = G.runFrom allowed' X k K S := by
  intro K
  induction K with
  | nil => intro k S _; rfl
  | cons e K ih =>
    intro k S h
    simp only [TypeGraph.runFrom]
    have h0 : allowed k e ↔ allowed' k e := by simpa using h 0 (by simp) e
    have hS : (if allowed k e ∧ G.FreeFor X S e then insert e S else S) =
        (if allowed' k e ∧ G.FreeFor X S e then insert e S else S) := by
      by_cases hf : G.FreeFor X S e
      · by_cases ha : allowed k e
        · rw [if_pos ⟨ha, hf⟩, if_pos ⟨h0.mp ha, hf⟩]
        · rw [if_neg (fun h' => ha h'.1), if_neg (fun h' => ha (h0.mpr h'.1))]
      · rw [if_neg (fun h' => hf h'.2), if_neg (fun h' => hf h'.2)]
    rw [hS]
    apply ih
    intro j hj e'
    have := h (j + 1) (by simp; omega) e'
    rwa [show k + (j + 1) = k + 1 + j by omega] at this

theorem runFrom_true_k (X : Set V) :
    ∀ (K : List E) (k k' : ℕ) (S : Finset E),
      G.runFrom (fun _ _ => True) X k K S = G.runFrom (fun _ _ => True) X k' K S := by
  intro K
  induction K with
  | nil => intro k k' S; rfl
  | cons e K ih => intro k k' S; simp only [TypeGraph.runFrom]; exact ih _ _ _

theorem verts_union (S T : Finset E) (v : V) : v ∈ G.verts (S ∪ T) ↔ v ∈ G.verts S ∨ v ∈ G.verts T := by
  simp only [TypeGraph.verts, Set.mem_ofPred_eq, Finset.mem_union]
  constructor
  · rintro ⟨f, hf | hf, hv⟩
    · exact Or.inl ⟨f, hf, hv⟩
    · exact Or.inr ⟨f, hf, hv⟩
  · rintro (⟨f, hf, hv⟩ | ⟨f, hf, hv⟩)
    · exact ⟨f, Or.inl hf, hv⟩
    · exact ⟨f, Or.inr hf, hv⟩

theorem greedy_union (S : Finset E) :
    ∀ (K : List E) (k : ℕ) (T : Finset E), Disjoint S T →
      G.runFrom (fun _ _ => True) ∅ k K (S ∪ T) = S ∪ G.runFrom (fun _ _ => True) (G.verts S) k K T ∧
      Disjoint S (G.runFrom (fun _ _ => True) (G.verts S) k K T) := by
  intro K
  induction K with
  | nil => intro k T h; exact ⟨rfl, h⟩
  | cons e K ih =>
    intro k T hST
    simp only [TypeGraph.runFrom, true_and]
    have hfree : G.FreeFor ∅ (S ∪ T) e ↔ G.FreeFor (G.verts S) T e := by
      simp only [TypeGraph.FreeFor, Set.mem_empty_iff_false, not_false_eq_true, true_and, verts_union]
      constructor
      · intro h v hv; have := h v hv; tauto
      · intro h v hv; have := h v hv; tauto
    by_cases hf : G.FreeFor (G.verts S) T e
    · rw [if_pos (hfree.mpr hf), if_pos hf]
      have heS : e ∉ S := by
        intro he
        obtain ⟨v, hv⟩ : ∃ v, v ∈ G.ends e := by
          induction G.ends e using Sym2.ind with
          | _ a b => exact ⟨a, Sym2.mem_mk_left a b⟩
        exact (hf v hv).1 ⟨e, he, hv⟩
      have hd : Disjoint S (insert e T) := Finset.disjoint_insert_right.mpr ⟨heS, hST⟩
      rw [← (ih (k + 1) (insert e T) hd).1]
      refine ⟨?_, (ih (k + 1) (insert e T) hd).2⟩
      congr 1
      ext x; simp only [Finset.mem_insert, Finset.mem_union]; tauto
    · rw [if_neg (fun h => hf (hfree.mp h)), if_neg hf]
      exact ih (k + 1) T hST

theorem expect_M1 (M : Finset E) (hM : EdmondsMatching65.Polyhedron.IsMatching G.toGraph M) (r : ℕ) :
    G.expectList r (fun K1 => ((M.filter fun e => e ∈ K1).card : ℝ)) =
      M.card * (1 - (1 - 1 / (Fintype.card E : ℝ)) ^ r) := by
  have hm : (0 : ℝ) < Fintype.card E := by exact_mod_cast ExpL.cardE_pos G
  have h1 : ∀ K1 : List E, ((M.filter fun e => e ∈ K1).card : ℝ) =
      ∑ e ∈ M, (1 - if ∀ f ∈ ({e} : Finset E), f ∉ K1 then (1 : ℝ) else 0) := by
    intro K1
    rw [Finset.card_filter]; push_cast
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases h : e ∈ K1 <;> simp [h]
  simp_rw [h1]
  rw [ExpL.expectList_sum]
  have h2 : ∀ e ∈ M, G.expectList r (fun K1 => 1 - if ∀ f ∈ ({e} : Finset E), f ∉ K1 then (1 : ℝ) else 0)
      = 1 - (1 - 1 / (Fintype.card E : ℝ)) ^ r := by
    intro e _
    rw [ExpL.expectList_sub, ExpL.expectList_const, ExpL.expectList_avoid, Finset.card_singleton]
    congr 2
    rw [Nat.cast_sub (ExpL.cardE_pos G), sub_div, div_self hm.ne']
    simp
  rw [Finset.sum_congr rfl h2, Finset.sum_const, nsmul_eq_mul]

end Decomp
namespace WRec
set_option linter.unusedSectionVars false
variable {V E : Type*} [Fintype V] [Fintype E] (G : TypeGraph V E)

theorem greedy_snoc (K : List E) (e : E) :
    G.greedySet ∅ (K ++ [e]) =
      if e ∈ G.freeEdges K then insert e (G.greedySet ∅ K) else G.greedySet ∅ K := by
  unfold TypeGraph.greedySet
  rw [Decomp.runFrom_append]
  simp only [TypeGraph.runFrom, true_and]
  have : G.FreeFor ∅ (G.runFrom (fun _ _ => True) ∅ 1 K ∅) e ↔ e ∈ G.freeEdges K := by
    unfold TypeGraph.freeEdges
    rw [Finset.mem_filter]
    simp [TypeGraph.FreeFor, TypeGraph.greedySet]
  by_cases h : e ∈ G.freeEdges K
  · rw [if_pos (this.mpr h), if_pos h]
  · rw [if_neg (fun h' => h (this.mp h')), if_neg h]

theorem free_not_mem (K : List E) (e : E) (h : e ∈ G.freeEdges K) : e ∉ G.greedySet ∅ K := by
  intro he
  obtain ⟨v, hv⟩ : ∃ v, v ∈ G.ends e := by
    induction G.ends e using Sym2.ind with
    | _ a b => exact ⟨a, Sym2.mem_mk_left a b⟩
  simp only [TypeGraph.freeEdges, Finset.mem_filter, Finset.mem_univ, true_and] at h
  exact h v hv ⟨e, he, hv⟩

theorem part (M : Finset E) (e : E) : e ∈ G.Ehat M \ M ↔ e ∉ G.Ebar M ∪ M := by
  simp only [Finset.mem_sdiff, Finset.mem_union, TypeGraph.Ebar, Finset.mem_univ, true_and]
  tauto

theorem w_snoc (M : Finset E) (ρ : ℝ) (K : List E) (e : E) :
    G.w M ρ (K ++ [e]) = G.w M ρ K +
      (if e ∈ G.freeEdges K then (if e ∈ G.Ehat M \ M then 1 else Real.exp ρ) else 0) := by
  unfold TypeGraph.w TypeGraph.gHat TypeGraph.gBar
  rw [greedy_snoc]
  by_cases hf : e ∈ G.freeEdges K
  · rw [if_pos hf, if_pos hf]
    have hn := free_not_mem G K e hf
    by_cases hA : e ∈ G.Ehat M \ M
    · have hB : e ∉ G.Ebar M ∪ M := (part G M e).mp hA
      rw [if_pos hA, Finset.insert_inter_of_mem hA, Finset.insert_inter_of_notMem hB,
        Finset.card_insert_of_notMem (fun h => hn (Finset.mem_inter.mp h).1)]
      push_cast; ring
    · have hB : e ∈ G.Ebar M ∪ M := by by_contra h; exact hA ((part G M e).mpr h)
      rw [if_neg hA, Finset.insert_inter_of_notMem hA, Finset.insert_inter_of_mem hB,
        Finset.card_insert_of_notMem (fun h => hn (Finset.mem_inter.mp h).1)]
      push_cast; ring
  · rw [if_neg hf, if_neg hf]; ring

theorem expectList_one (X : List E → ℝ) :
    G.expectList 1 X = (1 / (Fintype.card E : ℝ)) * ∑ e : E, X [e] := by
  rw [ExpL.expectList_succ]
  congr 1
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [ExpL.expectList_zero]

theorem w_recurrence (M : Finset E) (ρ : ℝ) (k : ℕ) :
    G.expectList (k + 1) (G.w M ρ) = G.expectList k (G.w M ρ) + G.expectList k (G.Delta M ρ) / G.m := by
  rw [ExpL.expectList_append G k 1]
  have hm : (0 : ℝ) < Fintype.card E := by exact_mod_cast ExpL.cardE_pos G
  have h1 : ∀ K : List E, G.expectList 1 (fun K2 => G.w M ρ (K ++ K2)) =
      G.w M ρ K + G.Delta M ρ K / G.m := by
    intro K
    rw [expectList_one]
    simp_rw [w_snoc]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    unfold TypeGraph.Delta TypeGraph.freeHat TypeGraph.freeBar TypeGraph.m
    have h2 : (∑ e : E, (if e ∈ G.freeEdges K then (if e ∈ G.Ehat M \ M then (1 : ℝ) else Real.exp ρ) else 0)) =
        ((G.freeEdges K ∩ (G.Ehat M \ M)).card : ℝ) + Real.exp ρ * ((G.freeEdges K ∩ (G.Ebar M ∪ M)).card : ℝ) := by
      have h3 : ∀ e : E, (if e ∈ G.freeEdges K then (if e ∈ G.Ehat M \ M then (1 : ℝ) else Real.exp ρ) else 0) =
          (if e ∈ G.freeEdges K ∩ (G.Ehat M \ M) then 1 else 0) +
            Real.exp ρ * (if e ∈ G.freeEdges K ∩ (G.Ebar M ∪ M) then 1 else 0) := by
        intro e
        have hp := part G M e
        by_cases hf : e ∈ G.freeEdges K
        · by_cases hA : e ∈ G.Ehat M \ M
          · have hB : e ∉ G.Ebar M ∪ M := hp.mp hA
            rw [if_pos hf, if_pos hA, if_pos (Finset.mem_inter.mpr ⟨hf, hA⟩),
              if_neg (fun h => hB (Finset.mem_inter.mp h).2)]
            ring
          · have hB : e ∈ G.Ebar M ∪ M := by by_contra h; exact hA (hp.mpr h)
            rw [if_pos hf, if_neg hA, if_neg (fun h => hA (Finset.mem_inter.mp h).2),
              if_pos (Finset.mem_inter.mpr ⟨hf, hB⟩)]
            ring
        · rw [if_neg hf, if_neg (fun h => hf (Finset.mem_inter.mp h).1),
            if_neg (fun h => hf (Finset.mem_inter.mp h).1)]
          ring
      rw [Finset.sum_congr rfl fun e _ => h3 e, Finset.sum_add_distrib, ← Finset.mul_sum,
        Finset.sum_boole, Finset.sum_boole]
      simp only [Finset.filter_mem_eq_inter, Finset.univ_inter]
    rw [h2]
    field_simp
  rw [ExpL.expectList_congr G k _ _ fun K _ => h1 K, ExpL.expectList_add]
  congr 1
  have : (fun K => G.Delta M ρ K / G.m) = (fun K => (1 / (G.m : ℝ)) * G.Delta M ρ K) := by
    funext K; ring
  rw [this, ExpL.expectList_mul_const]; ring

end WRec
namespace L311

set_option linter.unusedSectionVars false
variable {V E : Type*} [Fintype V] [Fintype E] (G : TypeGraph V E)

/-- The increment of `w` when `e` arrives after `K`. -/
noncomputable def inc (M : Finset E) (ρ : ℝ) (K : List E) (e : E) : ℝ :=
  if e ∈ G.freeEdges K then (if e ∈ G.Ehat M \ M then 1 else Real.exp ρ) else 0

theorem w_snoc' (M : Finset E) (ρ : ℝ) (K : List E) (e : E) :
    G.w M ρ (K ++ [e]) = G.w M ρ K + inc G M ρ K e := WRec.w_snoc G M ρ K e

theorem sum_inc (M : Finset E) (ρ : ℝ) (K : List E) : ∑ e, inc G M ρ K e = G.Delta M ρ K := by
  unfold inc TypeGraph.Delta TypeGraph.freeHat TypeGraph.freeBar
  have h3 : ∀ e : E, (if e ∈ G.freeEdges K then (if e ∈ G.Ehat M \ M then (1 : ℝ) else Real.exp ρ) else 0) =
      (if e ∈ G.freeEdges K ∩ (G.Ehat M \ M) then 1 else 0) +
        Real.exp ρ * (if e ∈ G.freeEdges K ∩ (G.Ebar M ∪ M) then 1 else 0) := by
    intro e
    have hp := WRec.part G M e
    by_cases hf : e ∈ G.freeEdges K
    · by_cases hA : e ∈ G.Ehat M \ M
      · have hB : e ∉ G.Ebar M ∪ M := hp.mp hA
        rw [if_pos hf, if_pos hA, if_pos (Finset.mem_inter.mpr ⟨hf, hA⟩),
          if_neg (fun h => hB (Finset.mem_inter.mp h).2)]
        ring
      · have hB : e ∈ G.Ebar M ∪ M := by by_contra h; exact hA (hp.mpr h)
        rw [if_pos hf, if_neg hA, if_neg (fun h => hA (Finset.mem_inter.mp h).2),
          if_pos (Finset.mem_inter.mpr ⟨hf, hB⟩)]
        ring
    · rw [if_neg hf, if_neg (fun h => hf (Finset.mem_inter.mp h).1),
        if_neg (fun h => hf (Finset.mem_inter.mp h).1)]
      ring
  rw [Finset.sum_congr rfl fun e _ => h3 e, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_boole, Finset.sum_boole]
  simp only [Finset.filter_mem_eq_inter, Finset.univ_inter]

theorem inc_nonneg (M : Finset E) (ρ : ℝ) (hρ : 0 ≤ ρ) (K : List E) (e : E) :
    0 ≤ inc G M ρ K e := by
  have := (Real.exp_pos ρ).le
  unfold inc; split_ifs <;> linarith

theorem inc_sq_le (M : Finset E) (ρ : ℝ) (hρ : 0 ≤ ρ) (K : List E) (e : E) :
    inc G M ρ K e ^ 2 ≤ Real.exp ρ * inc G M ρ K e := by
  have h1 : 1 ≤ Real.exp ρ := Real.one_le_exp hρ
  unfold inc; split_ifs <;> nlinarith

noncomputable def P (M : Finset E) (ρ : ℝ) (K : List E) : ℝ :=
  ∑ i ∈ Finset.range K.length, G.Delta M ρ (K.take i) / G.m

theorem P_snoc (M : Finset E) (ρ : ℝ) (K : List E) (e : E) :
    P G M ρ (K ++ [e]) = P G M ρ K + G.Delta M ρ K / G.m := by
  unfold P
  rw [List.length_append, List.length_singleton, Finset.sum_range_succ]
  congr 1
  · refine Finset.sum_congr rfl fun i hi => ?_
    rw [List.take_append_of_le_length (by simp at hi; omega)]
  · rw [List.take_left' rfl]

noncomputable def S (M : Finset E) (ρ : ℝ) (K : List E) : ℝ := G.w M ρ K - P G M ρ K

theorem S_nil (M : Finset E) (ρ : ℝ) : S G M ρ [] = 0 := by
  simp [S, P, TypeGraph.w, TypeGraph.gHat, TypeGraph.gBar, TypeGraph.greedySet, TypeGraph.runFrom]

theorem w_nil (M : Finset E) (ρ : ℝ) : G.w M ρ [] = 0 := by
  simp [TypeGraph.w, TypeGraph.gHat, TypeGraph.gBar, TypeGraph.greedySet, TypeGraph.runFrom]

/-- One step of the variance recursion. -/
theorem var_step (M : Finset E) (ρ : ℝ) (hρ : 0 ≤ ρ) (k : ℕ) :
    G.expectList (k + 1) (fun K => S G M ρ K ^ 2) ≤
      G.expectList k (fun K => S G M ρ K ^ 2) + Real.exp ρ * (G.expectList k (G.Delta M ρ) / G.m) := by
  rw [ExpL.expectList_append G k 1]
  have hc : (0 : ℝ) < Fintype.card E := by exact_mod_cast ExpL.cardE_pos G
  have hmE : (G.m : ℝ) = Fintype.card E := rfl
  have hpt : ∀ K : List E, G.expectList 1 (fun K2 => S G M ρ (K ++ K2) ^ 2) ≤
      S G M ρ K ^ 2 + Real.exp ρ * (G.Delta M ρ K / G.m) := by
    intro K
    rw [WRec.expectList_one]
    have hS : ∀ e, S G M ρ (K ++ [e]) = S G M ρ K + inc G M ρ K e - G.Delta M ρ K / G.m := by
      intro e; unfold S; rw [w_snoc', P_snoc]; ring
    simp_rw [hS]
    set s := S G M ρ K
    set D := G.Delta M ρ K
    set c := (Fintype.card E : ℝ)
    rw [hmE]
    have hexp : ∀ e, (s + inc G M ρ K e - D / c) ^ 2 =
        (s - D / c) ^ 2 + 2 * (s - D / c) * inc G M ρ K e + inc G M ρ K e ^ 2 := by
      intro e; ring
    rw [Finset.sum_congr rfl (fun e _ => hexp e), Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_const, ← Finset.mul_sum, Finset.card_univ, nsmul_eq_mul, sum_inc]
    have hQ : ∑ e, inc G M ρ K e ^ 2 ≤ Real.exp ρ * D := by
      calc ∑ e, inc G M ρ K e ^ 2 ≤ ∑ e, Real.exp ρ * inc G M ρ K e :=
            Finset.sum_le_sum fun e _ => inc_sq_le G M ρ hρ K e
        _ = Real.exp ρ * D := by rw [← Finset.mul_sum, sum_inc]
    have key : 1 / c * (c * (s - D / c) ^ 2 + 2 * (s - D / c) * D) = s ^ 2 - (D / c) ^ 2 := by
      field_simp; ring
    have : 1 / c * (c * (s - D / c) ^ 2 + 2 * (s - D / c) * D + ∑ e, inc G M ρ K e ^ 2) =
        s ^ 2 - (D / c) ^ 2 + (∑ e, inc G M ρ K e ^ 2) / c := by
      rw [mul_add, key]; ring
    rw [this]
    have h1 : (∑ e, inc G M ρ K e ^ 2) / c ≤ Real.exp ρ * (D / c) := by
      rw [div_le_iff₀ hc]
      have : Real.exp ρ * (D / c) * c = Real.exp ρ * D := by field_simp
      linarith
    nlinarith [sq_nonneg (D / c)]
  calc G.expectList k (fun K => G.expectList 1 (fun K2 => S G M ρ (K ++ K2) ^ 2))
      ≤ G.expectList k (fun K => S G M ρ K ^ 2 + Real.exp ρ * (G.Delta M ρ K / G.m)) :=
        ExpL.expectList_mono G k _ _ (fun K _ => hpt K)
    _ = _ := by
        rw [ExpL.expectList_add, ExpL.expectList_mul_const]
        congr 2
        have : (fun K => G.Delta M ρ K / G.m) = (fun K => (1 / (G.m : ℝ)) * G.Delta M ρ K) := by
          funext K; ring
        rw [this, ExpL.expectList_mul_const]; ring

theorem var_bound (M : Finset E) (ρ : ℝ) (hρ : 0 ≤ ρ) :
    ∀ k : ℕ, G.expectList k (fun K => S G M ρ K ^ 2) ≤ Real.exp ρ * G.expectList k (G.w M ρ) := by
  intro k
  induction k with
  | zero => rw [ExpL.expectList_zero, ExpL.expectList_zero, S_nil, w_nil]; simp
  | succ k ih =>
    have h1 := var_step G M ρ hρ k
    rw [WRec.w_recurrence G M ρ k]
    nlinarith

theorem hat_add_bar (M : Finset E) (K : List E) :
    (G.gHat M K : ℝ) + (G.gBar M K : ℝ) = G.gCount K := by
  unfold TypeGraph.gHat TypeGraph.gBar TypeGraph.gCount
  set S := G.greedySet ∅ K
  have h1 : S ∩ (G.Ebar M ∪ M) = S \ (G.Ehat M \ M) := by
    ext e
    constructor
    · intro h
      rw [Finset.mem_inter] at h
      rw [Finset.mem_sdiff]
      exact ⟨h.1, fun h' => (WRec.part G M e).mp h' h.2⟩
    · intro h
      rw [Finset.mem_sdiff] at h
      rw [Finset.mem_inter]
      refine ⟨h.1, ?_⟩
      by_contra hc
      exact h.2 ((WRec.part G M e).mpr hc)
  rw [h1]
  have h2 := Finset.card_sdiff_add_card_inter S (G.Ehat M \ M)
  have h3 : ((S \ (G.Ehat M \ M)).card : ℝ) + ((S ∩ (G.Ehat M \ M)).card : ℝ) = S.card := by
    exact_mod_cast h2
  linarith

theorem w_le (M : Finset E) (ρ : ℝ) (hρ : 0 ≤ ρ) (K : List E) :
    G.w M ρ K ≤ Real.exp ρ * G.nu := by
  have h1 := hat_add_bar G M K
  have hg : G.gCount K ≤ G.nu := LPc.card_le_nu G _ (LPc.greedy_matching G K)
  have hgR : (G.gCount K : ℝ) ≤ G.nu := by exact_mod_cast hg
  have he : 1 ≤ Real.exp ρ := Real.one_le_exp hρ
  have h0 : (0 : ℝ) ≤ G.gHat M K := Nat.cast_nonneg _
  have h0' : (0 : ℝ) ≤ G.gBar M K := Nat.cast_nonneg _
  unfold TypeGraph.w
  nlinarith

theorem w_nonneg (M : Finset E) (ρ : ℝ) (K : List E) : 0 ≤ G.w M ρ K := by
  unfold TypeGraph.w; positivity

theorem w_mono (M : Finset E) (ρ : ℝ) (hρ : 0 ≤ ρ) :
    ∀ (K2 K1 : List E), G.w M ρ K1 ≤ G.w M ρ (K1 ++ K2) := by
  intro K2
  induction K2 with
  | nil => intro K1; simp
  | cons e K2 ih =>
    intro K1
    have h1 := ih (K1 ++ [e])
    rw [List.append_assoc, List.singleton_append] at h1
    rw [w_snoc'] at h1
    have := inc_nonneg G M ρ hρ K1 e
    linarith

theorem w_take_le (M : Finset E) (ρ : ℝ) (hρ : 0 ≤ ρ) (K : List E) (i : ℕ) :
    G.w M ρ (K.take i) ≤ G.w M ρ K := by
  have := w_mono G M ρ hρ (K.drop i) (K.take i)
  rwa [List.take_append_drop] at this

end L311
namespace L311M

set_option linter.unusedSectionVars false
variable {V E : Type*} [Fintype V] [Fintype E] (G : TypeGraph V E)

theorem nu_le_m (M : Finset E) (hM : G.IsMaxMatching M) : (G.nu : ℝ) ≤ G.m := by
  have h1 := Comb.card_M G M hM
  have h2 : M.card ≤ Fintype.card E := Finset.card_le_univ M
  have : G.nu ≤ G.m := by rw [← h1]; exact h2
  exact_mod_cast this

/-- Real-number core of the pointwise bound on the bad event. -/
theorem real_core (L c n m k w P δ : ℝ) (hm : 0 < m) (hc : 0 < c) (hnm : n ≤ m) (hn : 0 < n)
    (hL : L = 0 + L) (hk1 : L * m / (n * c) - 1 < k) (hP : k * (c * n / m) ≤ P)
    (hcL : c ≤ δ * L / 4) (hw : w < (1 - δ / 2) * L) :
    w - P ≤ -(δ * L / 4) := by
  have h1 : (L * m / (n * c) - 1) * (c * n / m) ≤ k * (c * n / m) :=
    mul_le_mul_of_nonneg_right hk1.le (by positivity)
  have h2 : (L * m / (n * c) - 1) * (c * n / m) = L - c * (n / m) := by
    field_simp
  have h3 : c * (n / m) ≤ c := by
    have : n / m ≤ 1 := by rw [div_le_one hm]; exact hnm
    nlinarith
  linarith

theorem P_ge (ρ ϵ ϵ' : ℝ) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (hϵ : 0 < ϵ)
    (hLP : (1 - ϵ) * G.nu ≤ G.LPstar) (M : Finset E) (hM : G.IsMaxMatching M) (K : List E)
    (hw : G.w M ρ K ≤ ϵ' * G.nu) :
    (K.length : ℝ) * (cConst ρ ϵ ϵ' * G.nu / G.m) ≤ L311.P G M ρ K := by
  unfold L311.P
  have hm : (0 : ℝ) < G.m := by have := ExpL.cardE_pos G; exact_mod_cast this
  have : ∀ i ∈ Finset.range K.length, cConst ρ ϵ ϵ' * G.nu / G.m ≤ G.Delta M ρ (K.take i) / G.m := by
    intro i _
    have hwi : G.w M ρ (K.take i) ≤ ϵ' * G.nu := le_trans (L311.w_take_le G M ρ hρ₀ K i) hw
    exact div_le_div_of_nonneg_right (lemma_3_10 G ϵ hϵ hLP ρ hρ₀ hρ₁ ϵ' M hM (K.take i) hwi) hm.le
  have := Finset.sum_le_sum this
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at this
  exact this

theorem S2_bound (M : Finset E) (ρ : ℝ) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (k : ℕ) :
    G.expectList k (fun K => L311.S G M ρ K ^ 2) ≤ 9 * G.nu := by
  have h2 := L311.var_bound G M ρ hρ₀ k
  have h3 : G.expectList k (G.w M ρ) ≤ Real.exp ρ * G.nu := by
    have := ExpL.expectList_mono G k _ (fun _ => Real.exp ρ * G.nu) (fun K _ => L311.w_le G M ρ hρ₀ K)
    rwa [ExpL.expectList_const] at this
  have hκ1 : 1 ≤ Real.exp ρ := Real.one_le_exp hρ₀
  have hκ3 : Real.exp ρ ≤ 3 := by
    have h1 : Real.exp ρ ≤ Real.exp 1 := Real.exp_le_exp.mpr hρ₁
    have h2 := Real.exp_one_lt_d9
    linarith
  have hn : (0 : ℝ) ≤ G.nu := Nat.cast_nonneg _
  have h4 : Real.exp ρ * G.expectList k (G.w M ρ) ≤ Real.exp ρ * (Real.exp ρ * G.nu) :=
    mul_le_mul_of_nonneg_left h3 (by linarith)
  have h5 : Real.exp ρ * Real.exp ρ ≤ 9 := by nlinarith
  have h6 : Real.exp ρ * (Real.exp ρ * G.nu) ≤ 9 * G.nu := by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h5 hn
  linarith

theorem cheb_const (δ ϵ' n : ℝ) (hδ : 0 < δ) (hϵ' : 0 < ϵ') (hn : 0 < n)
    (hn1 : 288 / (δ ^ 3 * ϵ' ^ 2) ≤ n) :
    1 / (δ * (ϵ' * n) / 4) ^ 2 * (9 * n) ≤ δ / 2 := by
  rw [div_le_iff₀ (by positivity)] at hn1
  have : 1 / (δ * (ϵ' * n) / 4) ^ 2 * (9 * n) = 144 / (δ ^ 2 * ϵ' ^ 2 * n) := by
    field_simp; ring
  rw [this, div_le_iff₀ (by positivity)]
  nlinarith

theorem final_real (δ L E I : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) (hL : 0 < L) (hI : I ≤ δ / 2)
    (hE : (1 - δ / 2) * L * (1 - I) ≤ E) : (1 - δ) * L ≤ E := by
  have hpos : 0 ≤ (1 - δ / 2) * L := by nlinarith
  have : (1 - δ / 2) * L * (1 - δ / 2) ≤ (1 - δ / 2) * L * (1 - I) :=
    mul_le_mul_of_nonneg_left (by linarith) hpos
  nlinarith [sq_nonneg δ]

theorem bound (ρ ϵ ϵ' : ℝ) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (hϵ : 0 < ϵ) (hϵ' : 0 < ϵ')
    (hc : 0 < cConst ρ ϵ ϵ') (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1)
    (hLP : (1 - ϵ) * G.nu ≤ G.LPstar) (M : Finset E) (hM : G.IsMaxMatching M)
    (hn1 : 288 / (δ ^ 3 * ϵ' ^ 2) ≤ G.nu) (hn2 : 4 * cConst ρ ϵ ϵ' / (δ * ϵ') ≤ G.nu) :
    (1 - δ) * ϵ' * G.nu ≤ G.expectList ⌊ϵ' * G.m / cConst ρ ϵ ϵ'⌋₊ (G.w M ρ) := by
  have hn : (0 : ℝ) < G.nu := by have := LPc.nu_pos G; exact_mod_cast this
  have hm : (0 : ℝ) < G.m := by have := ExpL.cardE_pos G; exact_mod_cast this
  have hnm := nu_le_m G M hM
  have hcL : cConst ρ ϵ ϵ' ≤ δ * (ϵ' * G.nu) / 4 := by
    rw [div_le_iff₀ (by positivity)] at hn2
    nlinarith
  set k := ⌊ϵ' * G.m / cConst ρ ϵ ϵ'⌋₊ with hkdef
  have hk1 : (ϵ' * G.nu) * G.m / (G.nu * cConst ρ ϵ ϵ') - 1 < (k : ℝ) := by
    have := Nat.lt_floor_add_one (ϵ' * G.m / cConst ρ ϵ ϵ')
    rw [← hkdef] at this
    have heq : (ϵ' * G.nu) * G.m / (G.nu * cConst ρ ϵ ϵ') = ϵ' * G.m / cConst ρ ϵ ϵ' := by
      field_simp
    rw [heq]; linarith
  let Ind : List E → ℝ := fun K => if G.w M ρ K < (1 - δ / 2) * (ϵ' * G.nu) then 1 else 0
  have hpt1 : ∀ K : List E, K.length = k →
      Ind K ≤ (1 / (δ * (ϵ' * G.nu) / 4) ^ 2) * L311.S G M ρ K ^ 2 := by
    intro K hK
    by_cases hA : G.w M ρ K < (1 - δ / 2) * (ϵ' * G.nu)
    · simp only [Ind, if_pos hA]
      have hw : G.w M ρ K ≤ ϵ' * G.nu := by
        have : (1 - δ / 2) * (ϵ' * G.nu) ≤ ϵ' * G.nu := by nlinarith [mul_pos hϵ' hn]
        linarith
      have hP := P_ge G ρ ϵ ϵ' hρ₀ hρ₁ hϵ hLP M hM K hw
      rw [hK] at hP
      have hS := real_core (ϵ' * G.nu) (cConst ρ ϵ ϵ') G.nu G.m k (G.w M ρ K) (L311.P G M ρ K) δ
        hm hc hnm hn (by ring) hk1 hP hcL hA
      have ha : 0 < δ * (ϵ' * G.nu) / 4 := by positivity
      have hS' : L311.S G M ρ K ≤ -(δ * (ϵ' * G.nu) / 4) := hS
      have hS2 : (δ * (ϵ' * G.nu) / 4) ^ 2 ≤ L311.S G M ρ K ^ 2 := by nlinarith
      rw [one_div, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
      linarith
    · simp only [Ind, if_neg hA]; positivity
  have hpt2 : ∀ K : List E, K.length = k →
      (1 - δ / 2) * (ϵ' * G.nu) * (1 - Ind K) ≤ G.w M ρ K := by
    intro K _
    by_cases hA : G.w M ρ K < (1 - δ / 2) * (ϵ' * G.nu)
    · simp only [Ind, if_pos hA, sub_self, mul_zero]; exact L311.w_nonneg G M ρ K
    · simp only [Ind, if_neg hA, sub_zero, mul_one]; push_neg at hA; exact hA
  have hEInd : G.expectList k Ind ≤ δ / 2 := by
    have h1 := ExpL.expectList_mono G k _ _ hpt1
    rw [ExpL.expectList_mul_const] at h1
    have h4 := S2_bound G M ρ hρ₀ hρ₁ k
    have h5 : 1 / (δ * (ϵ' * G.nu) / 4) ^ 2 * G.expectList k (fun K => L311.S G M ρ K ^ 2) ≤
        1 / (δ * (ϵ' * G.nu) / 4) ^ 2 * (9 * G.nu) :=
      mul_le_mul_of_nonneg_left h4 (by positivity)
    have h6 := cheb_const δ ϵ' G.nu hδ hϵ' hn hn1
    linarith
  have hE := ExpL.expectList_mono G k _ _ hpt2
  rw [ExpL.expectList_mul_const, ExpL.expectList_sub, ExpL.expectList_const] at hE
  have := final_real δ (ϵ' * G.nu) _ _ hδ hδ1 (by positivity) hEInd hE
  linarith

end L311M

end KIIDEdgeMatch

open KIIDEdgeMatch Classical in
theorem solution (ρ ϵ ϵ' : ℝ) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (hϵ : 0 < ϵ) (hϵ' : 0 < ϵ')
    (hc : 0 < cConst ρ ϵ ϵ') :
    ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ (V E : Type u) [Fintype V] [Fintype E] (G : TypeGraph V E),
      N ≤ G.nu → (1 - ϵ) * G.nu ≤ G.LPstar → ∀ M : Finset E, G.IsMaxMatching M →
        (1 - δ) * ϵ' * G.nu ≤ G.expectList ⌊ϵ' * G.m / cConst ρ ϵ ϵ'⌋₊ (G.w M ρ) := by
  intro δ hδ
  by_cases hδ1 : 1 ≤ δ
  · refine ⟨0, fun V E _ _ G _ _ M _ => ?_⟩
    have h0 : 0 ≤ G.expectList ⌊ϵ' * G.m / cConst ρ ϵ ϵ'⌋₊ (G.w M ρ) :=
      ExpL.expectList_nonneg _ _ _ (fun K _ => L311.w_nonneg G M ρ K)
    have : (1 - δ) * ϵ' * G.nu ≤ 0 := by
      have : (1 - δ) * ϵ' ≤ 0 := by nlinarith
      exact mul_nonpos_of_nonpos_of_nonneg this (Nat.cast_nonneg _)
    linarith
  · push_neg at hδ1
    refine ⟨⌈288 / (δ ^ 3 * ϵ' ^ 2) + 4 * cConst ρ ϵ ϵ' / (δ * ϵ')⌉₊, ?_⟩
    intro V E _ _ G hN hLP M hM
    have hN' : 288 / (δ ^ 3 * ϵ' ^ 2) + 4 * cConst ρ ϵ ϵ' / (δ * ϵ') ≤ G.nu :=
      (Nat.le_ceil _).trans (by exact_mod_cast hN)
    have h1 : 0 ≤ 288 / (δ ^ 3 * ϵ' ^ 2) := by positivity
    have h2 : 0 ≤ 4 * cConst ρ ϵ ϵ' / (δ * ϵ') := by positivity
    exact L311M.bound G ρ ϵ ϵ' hρ₀ hρ₁ hϵ hϵ' hc δ hδ hδ1 hLP M hM (by linarith) (by linarith)
