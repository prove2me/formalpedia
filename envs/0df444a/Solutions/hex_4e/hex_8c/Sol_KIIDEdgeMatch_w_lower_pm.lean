-- Prove2me | solution 1 for KIIDEdgeMatch.w_lower_pm
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T06:04:26.73081+00:00
-- url     : https://prove2.me/submissions/cc411f3a-331b-4393-8392-57a57ac46b2a

import Mathlib
import Definitions.hex_85.hex_83.Def_KIIDEdgeMatch_Analysis_Notation
import Theorems.hex_06.hex_05.Thm_KIIDEdgeMatch_lemma_3_6
import Theorems.hex_5c.hex_66.Thm_KIIDEdgeMatch_w_recurrence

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
namespace WNum

/-- Certified lower bounds (in thousandths) for `log((1 - a_j)/(0.01 + a_j))`. -/
def Lt : List ℕ := [4356, 4155, 3988, 3843, 3717, 3603, 3501, 3408, 3322, 3243, 3169, 3100, 3035, 2973, 2915, 2860, 2807, 2757, 2708, 2662, 2618, 2575, 2533, 2494, 2455, 2418, 2381, 2346, 2312, 2279, 2246, 2215, 2184, 2154, 2124, 2096, 2068, 2040, 2013, 1987, 1961, 1936, 1911, 1886, 1862, 1839, 1816, 1793, 1770, 1748, 1727, 1705, 1684, 1663, 1643, 1623, 1603, 1583, 1563, 1544]

noncomputable def Lv (j : ℕ) : ℝ := ((Lt.getD j 0 : ℕ) : ℝ) / 1000

noncomputable def aj (j : ℕ) : ℝ := ((j : ℝ) + 1) * (0.1676 / 60)

noncomputable def β (j : ℕ) : ℝ := (1 - aj j) * Lv j + 1.5857 * (1 - 2 * aj j)

noncomputable def T (x : ℝ) : ℝ :=
  1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120 + x ^ 6 / 720 + x ^ 7 / 5040 +
    x ^ 8 * 9 / (40320 * 8)

theorem exp_le_T (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) : Real.exp x ≤ T x := by
  have h := Real.exp_bound' h0 h1 (n := 8) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
  unfold T
  norm_num at h ⊢
  linarith

theorem exp_le_T5 (L : ℝ) (h0 : 0 ≤ L) (h1 : L ≤ 5) : Real.exp L ≤ T (L / 5) ^ 5 := by
  have h : Real.exp L = Real.exp (L / 5) ^ 5 := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  rw [h]
  exact pow_le_pow_left₀ (Real.exp_pos _).le (exp_le_T _ (by linarith) (by linarith)) 5

theorem log_ge (j : ℕ) (hj : j < 60) : Lv j ≤ Real.log ((1 - aj j) / (0.01 + aj j)) := by
  have ha0 : 0 < aj j := by unfold aj; positivity
  have ha1 : aj j < 1 := by
    unfold aj
    have : (j : ℝ) + 1 ≤ 60 := by exact_mod_cast hj
    nlinarith
  rw [Real.le_log_iff_exp_le (div_pos (by linarith) (by linarith))]
  refine le_trans (exp_le_T5 _ ?_ ?_) ?_
  · unfold Lv; positivity
  · interval_cases j <;> norm_num [Lv, Lt]
  · interval_cases j <;> norm_num [Lv, Lt, T, aj]

theorem sum_lt : ∑ j ∈ Finset.range 60, (0.1676 / 60) / β j < 0.05 := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, β, aj, Lv, Lt]
  norm_num

end WNum
namespace WL

set_option linter.unusedSectionVars false
variable {V E : Type*} [Fintype V] [Fintype E] (G : TypeGraph V E)

theorem nu_le_card (M : Finset E) (hM : G.IsMaxMatching M) : G.nu ≤ M.card := by
  unfold TypeGraph.nu
  refine Finset.sup_le fun M' hM' => ?_
  have := hM.2 M' (Finset.mem_filter.mp hM').2
  simpa using this

theorem card_M (M : Finset E) (hM : G.IsMaxMatching M) : M.card = G.nu :=
  le_antisymm (LPc.card_le_nu G M hM.1) (nu_le_card G M hM)

theorem vsetM_univ (hPM : G.HasPerfectMatching) (M : Finset E) (hM : G.IsMaxMatching M) :
    LPc.vset G M = Finset.univ := by
  apply Finset.eq_univ_of_card
  rw [LPc.card_vset G M hM.1, LPc.card_V_pm G hPM, card_M G M hM]

theorem Ehat_univ (hPM : G.HasPerfectMatching) (M : Finset E) (hM : G.IsMaxMatching M) :
    G.Ehat M = Finset.univ := by
  ext e
  simp only [TypeGraph.Ehat, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  intro v _
  have : v ∈ LPc.vset G M := by rw [vsetM_univ G hPM M hM]; exact Finset.mem_univ v
  simpa [LPc.vset, TypeGraph.Vhat] using this

theorem Ebar_empty (hPM : G.HasPerfectMatching) (M : Finset E) (hM : G.IsMaxMatching M) :
    G.Ebar M = ∅ := by
  unfold TypeGraph.Ebar; rw [Ehat_univ G hPM M hM, Finset.sdiff_self]

theorem Delta_eq (hPM : G.HasPerfectMatching) (M : Finset E) (hM : G.IsMaxMatching M) (ρ : ℝ)
    (K : List E) :
    G.Delta M ρ K = ((G.freeEdges K).card : ℝ) +
      (Real.exp ρ - 1) * ((G.freeEdges K ∩ M).card : ℝ) := by
  unfold TypeGraph.Delta TypeGraph.freeHat TypeGraph.freeBar
  rw [Ehat_univ G hPM M hM, Ebar_empty G hPM M hM, Finset.empty_union]
  have h1 : G.freeEdges K ∩ (Finset.univ \ M) = G.freeEdges K \ M := by
    ext e; simp
  rw [h1]
  have h2 := Finset.card_sdiff_add_card_inter (G.freeEdges K) M
  have h3 : ((G.freeEdges K \ M).card : ℝ) + ((G.freeEdges K ∩ M).card : ℝ) =
      ((G.freeEdges K).card : ℝ) := by exact_mod_cast h2
  linarith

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

/-- `b` is decreasing on `[0, 0.4]`. -/
theorem b_anti (z₁ z₂ : ℝ) (h0 : 0 ≤ z₁) (h12 : z₁ ≤ z₂) (h2 : z₂ ≤ 0.4) :
    bODE 0.01 0.95 z₂ ≤ bODE 0.01 0.95 z₁ := by
  unfold bODE
  have hr1 : 0 < (1 - z₂) / (0.01 + z₂) := div_pos (by linarith) (by linarith)
  have hr2 : (1 - z₂) / (0.01 + z₂) ≤ (1 - z₁) / (0.01 + z₁) :=
    div_le_div₀ (by linarith) (by linarith) (by linarith) (by linarith)
  have hL : Real.log ((1 - z₂) / (0.01 + z₂)) ≤ Real.log ((1 - z₁) / (0.01 + z₁)) :=
    Real.log_le_log hr1 hr2
  have hL0 : 0 ≤ Real.log ((1 - z₂) / (0.01 + z₂)) := by
    apply Real.log_nonneg; rw [le_div_iff₀ (by linarith)]; linarith
  have he : 1 ≤ Real.exp 0.95 := Real.one_le_exp (by norm_num)
  have hm : (1 - z₂) * Real.log ((1 - z₂) / (0.01 + z₂)) ≤
      (1 - z₁) * Real.log ((1 - z₁) / (0.01 + z₁)) :=
    mul_le_mul (by linarith) hL hL0 (by linarith)
  nlinarith

theorem exp095_ge : (2.5857 : ℝ) ≤ Real.exp 0.95 := by
  have h := Real.sum_le_exp_of_nonneg (x := 0.95) (by norm_num) 10
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
  norm_num at h
  linarith

theorem aj_le (j : ℕ) (hj : j < 60) : WNum.aj j ≤ 0.1676 := by
  unfold WNum.aj
  have : (j : ℝ) + 1 ≤ 60 := by exact_mod_cast hj
  nlinarith

theorem aj_pos (j : ℕ) : 0 < WNum.aj j := by unfold WNum.aj; positivity

theorem β_le_b (j : ℕ) (hj : j < 60) : WNum.β j ≤ bODE 0.01 0.95 (WNum.aj j) := by
  have hl := WNum.log_ge j hj
  have ha := aj_le j hj
  have ha0 := aj_pos j
  have he := exp095_ge
  unfold bODE WNum.β
  have h1 : (1 - WNum.aj j) * WNum.Lv j ≤
      (1 - WNum.aj j) * Real.log ((1 - WNum.aj j) / (0.01 + WNum.aj j)) :=
    mul_le_mul_of_nonneg_left hl (by linarith)
  have h2 : 1.5857 * (1 - 2 * WNum.aj j) ≤ (Real.exp 0.95 - 1) * (1 - 2 * WNum.aj j) :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  linarith

theorem β_pos (j : ℕ) (hj : j < 60) : 0 < WNum.β j := by
  have ha := aj_le j hj
  have hL : 0 ≤ WNum.Lv j := by unfold WNum.Lv; positivity
  unfold WNum.β
  have : 0 ≤ (1 - WNum.aj j) * WNum.Lv j := mul_nonneg (by linarith) hL
  nlinarith

/-! ### The potential -/

noncomputable def hh : ℝ := 0.1676 / 60

noncomputable def clip (j : ℕ) (z : ℝ) : ℝ := min (max (z - j * hh) 0) hh

noncomputable def Ψ (z : ℝ) : ℝ := ∑ j ∈ Finset.range 60, clip j z / WNum.β j

theorem hh_pos : 0 < hh := by unfold hh; norm_num

theorem clip_nonneg (j : ℕ) (z : ℝ) : 0 ≤ clip j z := by
  unfold clip; exact le_min (le_max_right _ _) hh_pos.le

theorem clip_le (j : ℕ) (z : ℝ) : clip j z ≤ hh := min_le_right _ _

theorem clip_mono (j : ℕ) {z z' : ℝ} (h : z ≤ z') : clip j z ≤ clip j z' := by
  unfold clip
  exact min_le_min_right _ (max_le_max_right _ (by linarith))

theorem clip_full (j : ℕ) (z : ℝ) (h : (j + 1 : ℝ) * hh ≤ z) : clip j z = hh := by
  unfold clip
  apply min_eq_right
  have : hh ≤ z - j * hh := by linarith
  exact le_trans this (le_max_left _ _)

theorem sum_clip (z : ℝ) (hz : 0 ≤ z) : ∀ N : ℕ, ∑ j ∈ Finset.range N, clip j z = min z (N * hh) := by
  intro N
  induction N with
  | zero => simp [hz]
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    unfold clip
    push_cast
    have hh0 := hh_pos
    rcases le_total z (N * hh) with h | h
    · rw [min_eq_left h, max_eq_right (by linarith : z - (N : ℝ) * hh ≤ 0), min_eq_left hh0.le,
        min_eq_left (by linarith : z ≤ ((N : ℝ) + 1) * hh)]; ring
    · rw [min_eq_right h]
      rcases le_total z ((N + 1) * hh) with h' | h'
      · rw [min_eq_left h', max_eq_left (by linarith), min_eq_left (by linarith)]; ring
      · rw [min_eq_right h', max_eq_left (by linarith), min_eq_right (by linarith)]; ring

theorem Ψ_nonneg (z : ℝ) : 0 ≤ Ψ z :=
  Finset.sum_nonneg fun j hj => div_nonneg (clip_nonneg j z) (β_pos j (Finset.mem_range.mp hj)).le

theorem Ψ_lt (z : ℝ) : Ψ z < 0.05 := by
  have h : Ψ z ≤ ∑ j ∈ Finset.range 60, (0.1676 / 60) / WNum.β j := by
    refine Finset.sum_le_sum fun j hj => ?_
    exact div_le_div_of_nonneg_right (clip_le j z) (β_pos j (Finset.mem_range.mp hj)).le
  exact lt_of_le_of_lt h WNum.sum_lt

theorem aj_eq (j : ℕ) : WNum.aj j = ((j : ℝ) + 1) * hh := rfl

/-- The potential increases by at least `(z' - z)/b(z)`. -/
theorem Ψ_step (z z' : ℝ) (h0 : 0 ≤ z) (hzz : z ≤ z') (hz' : z' ≤ 0.1676) :
    (z' - z) / bODE 0.01 0.95 z ≤ Ψ z' - Ψ z := by
  have hbz : 0 < bODE 0.01 0.95 z := by
    have := β_le_b 59 (by norm_num)
    have h2 := b_anti z (WNum.aj 59) h0 (by rw [aj_eq]; unfold hh; norm_num; linarith)
      (by rw [aj_eq]; unfold hh; norm_num)
    have := β_pos 59 (by norm_num)
    linarith
  unfold Ψ
  rw [← Finset.sum_sub_distrib]
  have hsum : ∑ j ∈ Finset.range 60, (clip j z' - clip j z) = z' - z := by
    rw [Finset.sum_sub_distrib, sum_clip z' (by linarith), sum_clip z h0]
    have : (60 : ℕ) * hh = 0.1676 := by unfold hh; norm_num
    push_cast at this ⊢
    rw [this, min_eq_left hz', min_eq_left (by linarith)]
  rw [← hsum, Finset.sum_div]
  refine Finset.sum_le_sum fun j hj => ?_
  have hj' := Finset.mem_range.mp hj
  have hd : 0 ≤ clip j z' - clip j z := by linarith [clip_mono j hzz]
  rw [← sub_div]
  rcases eq_or_lt_of_le hd with h | h
  · rw [← h]; simp
  · -- some progress inside block `j` forces `z < a_j`
    have hzj : z < WNum.aj j := by
      by_contra hc
      push_neg at hc
      rw [aj_eq] at hc
      have := clip_full j z hc
      have := clip_full j z' (by linarith)
      linarith
    have hβ : WNum.β j ≤ bODE 0.01 0.95 z :=
      (β_le_b j hj').trans (b_anti z (WNum.aj j) h0 hzj.le (by linarith [aj_le j hj']))
    exact div_le_div_of_nonneg_left hd (β_pos j hj') hβ

end WL
namespace WLM

set_option linter.unusedSectionVars false
variable {V E : Type*} [Fintype V] [Fintype E] (G : TypeGraph V E)

theorem b_pos (z : ℝ) (h0 : 0 ≤ z) (h1 : z ≤ 0.1676) : 0 < bODE 0.01 0.95 z := by
  have := WL.β_le_b 59 (by norm_num)
  have h2 := WL.b_anti z (WNum.aj 59) h0 (by rw [WL.aj_eq]; unfold WL.hh; norm_num; linarith)
    (by rw [WL.aj_eq]; unfold WL.hh; norm_num)
  have := WL.β_pos 59 (by norm_num)
  linarith

theorem b_scale (n t : ℝ) (hn : 0 < n) :
    n * bODE 0.01 0.95 (t / n) =
      (n - t) * Real.log ((n - t) / (0.01 * n + t)) + (Real.exp 0.95 - 1) * (n - 2 * t) := by
  unfold bODE
  have hr : (1 - t / n) / (0.01 + t / n) = (n - t) / (0.01 * n + t) := by
    field_simp
  rw [hr]
  field_simp

theorem Delta_nonneg (M : Finset E) (K : List E) : 0 ≤ G.Delta M 0.95 K := by
  unfold TypeGraph.Delta; positivity

theorem Ew_succ_ge (M : Finset E) (k : ℕ) :
    G.expectList k (G.w M 0.95) ≤ G.expectList (k + 1) (G.w M 0.95) := by
  rw [w_recurrence G M 0.95 k]
  have h1 : 0 ≤ G.expectList k (G.Delta M 0.95) :=
    ExpL.expectList_nonneg _ _ _ (fun K _ => Delta_nonneg G M K)
  have := div_nonneg h1 (Nat.cast_nonneg (α := ℝ) G.m)
  linarith

/-- One step of inequality (8): `E[w(k+1)] ≥ E[w(k)] + n·b(E[w(k)]/n)/m` while `E[w(k)] ≤ 0.1676 n`. -/
theorem step (hPM : G.HasPerfectMatching) (hLP : (1 - 0.01) * (G.nu : ℝ) ≤ G.LPstar)
    (M : Finset E) (hM : G.IsMaxMatching M) (k : ℕ)
    (hz : G.expectList k (G.w M 0.95) ≤ 0.1676 * G.nu) :
    G.expectList k (G.w M 0.95) +
        (G.nu : ℝ) * bODE 0.01 0.95 (G.expectList k (G.w M 0.95) / G.nu) / G.m ≤
      G.expectList (k + 1) (G.w M 0.95) := by
  rw [w_recurrence G M 0.95 k]
  have hn : (0 : ℝ) < G.nu := by have := LPc.nu_pos G; exact_mod_cast this
  have hΔ : G.expectList k (G.Delta M 0.95) =
      G.expectList k (fun K => ((G.freeEdges K).card : ℝ)) +
        (Real.exp 0.95 - 1) * G.expectList k (fun K => ((G.freeEdges K ∩ M).card : ℝ)) := by
    rw [ExpL.expectList_congr G k _ (fun K => ((G.freeEdges K).card : ℝ) +
        (Real.exp 0.95 - 1) * ((G.freeEdges K ∩ M).card : ℝ))
        (fun K _ => WL.Delta_eq G hPM M hM 0.95 K),
      ExpL.expectList_add, ExpL.expectList_mul_const]
  have hFM : (G.nu : ℝ) - 2 * G.expectList k (fun K => (G.gCount K : ℝ)) ≤
      G.expectList k (fun K => ((G.freeEdges K ∩ M).card : ℝ)) := by
    have := ExpL.expectList_mono G k (fun K => (G.nu : ℝ) - 2 * (G.gCount K : ℝ)) _
      (fun K _ => WL.FM_ge G M hM K)
    rw [ExpL.expectList_sub, ExpL.expectList_const, ExpL.expectList_mul_const] at this
    exact this
  have hgw : G.expectList k (fun K => (G.gCount K : ℝ)) ≤ G.expectList k (G.w M 0.95) :=
    ExpL.expectList_mono G k _ _ (fun K _ => WL.g_le_w G M 0.95 (by norm_num) K)
  have hg0 : 0 ≤ G.expectList k (fun K => (G.gCount K : ℝ)) :=
    ExpL.expectList_nonneg _ _ _ (fun _ _ => Nat.cast_nonneg _)
  have h36 := lemma_3_6 G hPM 0.01 (by norm_num) hLP k
  set Eg := G.expectList k (fun K => (G.gCount K : ℝ))
  set Ew := G.expectList k (G.w M 0.95)
  set n := (G.nu : ℝ)
  have hbeq := b_scale n Eg hn
  have hmono : bODE 0.01 0.95 (Ew / n) ≤ bODE 0.01 0.95 (Eg / n) := by
    apply WL.b_anti
    · exact div_nonneg hg0 hn.le
    · exact div_le_div_of_nonneg_right hgw hn.le
    · rw [div_le_iff₀ hn]; linarith
  have he : 1 ≤ Real.exp 0.95 := Real.one_le_exp (by norm_num)
  have hΔge : n * bODE 0.01 0.95 (Ew / n) ≤ G.expectList k (G.Delta M 0.95) := by
    rw [hΔ]
    have h1 : n * bODE 0.01 0.95 (Ew / n) ≤ n * bODE 0.01 0.95 (Eg / n) :=
      mul_le_mul_of_nonneg_left hmono hn.le
    have h2 : (Real.exp 0.95 - 1) * (n - 2 * Eg) ≤
        (Real.exp 0.95 - 1) * G.expectList k (fun K => ((G.freeEdges K ∩ M).card : ℝ)) :=
      mul_le_mul_of_nonneg_left hFM (by linarith)
    linarith
  have hm : (0 : ℝ) ≤ G.m := Nat.cast_nonneg _
  have := div_le_div_of_nonneg_right hΔge hm
  linarith

noncomputable def Z (M : Finset E) (k : ℕ) : ℝ := G.expectList k (G.w M 0.95) / G.nu

theorem main (hPM : G.HasPerfectMatching) (hLP : (1 - 0.01) * (G.nu : ℝ) ≤ G.LPstar)
    (M : Finset E) (hM : G.IsMaxMatching M) :
    ∀ k : ℕ, 0.1676 ≤ Z G M k ∨ (k : ℝ) / G.m ≤ WL.Ψ (Z G M k) := by
  have hn : (0 : ℝ) < G.nu := by have := LPc.nu_pos G; exact_mod_cast this
  have hm : (0 : ℝ) < G.m := by have := ExpL.cardE_pos G; exact_mod_cast this
  have hZ0 : ∀ k, 0 ≤ Z G M k := fun k =>
    div_nonneg (ExpL.expectList_nonneg _ _ _ (fun K _ => by unfold TypeGraph.w; positivity)) hn.le
  have hZmono : ∀ k, Z G M k ≤ Z G M (k + 1) := fun k =>
    div_le_div_of_nonneg_right (Ew_succ_ge G M k) hn.le
  intro k
  induction k with
  | zero => right; simp only [Nat.cast_zero, zero_div]; exact WL.Ψ_nonneg _
  | succ k ih =>
    by_cases h : 0.1676 ≤ Z G M (k + 1)
    · left; exact h
    · right
      push_neg at h
      have hk : Z G M k < 0.1676 := lt_of_le_of_lt (hZmono k) h
      have ih' : (k : ℝ) / G.m ≤ WL.Ψ (Z G M k) := by
        rcases ih with h' | h'
        · exact absurd h' (not_le.mpr hk)
        · exact h'
      have hst := step G hPM hLP M hM k (by
        unfold Z at hk; rw [div_lt_iff₀ hn] at hk; linarith)
      have hb := b_pos (Z G M k) (hZ0 k) hk.le
      have hinc : bODE 0.01 0.95 (Z G M k) / G.m ≤ Z G M (k + 1) - Z G M k := by
        unfold Z at hb ⊢
        have : G.expectList k (G.w M 0.95) / G.nu +
            bODE 0.01 0.95 (G.expectList k (G.w M 0.95) / G.nu) / G.m ≤
            G.expectList (k + 1) (G.w M 0.95) / G.nu := by
          rw [le_div_iff₀ hn]
          have : (G.expectList k (G.w M 0.95) / G.nu +
              bODE 0.01 0.95 (G.expectList k (G.w M 0.95) / G.nu) / G.m) * G.nu =
              G.expectList k (G.w M 0.95) +
                (G.nu : ℝ) * bODE 0.01 0.95 (G.expectList k (G.w M 0.95) / G.nu) / G.m := by
            field_simp
          rw [this]; exact hst
        linarith
      have hps := WL.Ψ_step (Z G M k) (Z G M (k + 1)) (hZ0 k) (hZmono k) h.le
      have h1m : 1 / (G.m : ℝ) ≤ (Z G M (k + 1) - Z G M k) / bODE 0.01 0.95 (Z G M k) := by
        rw [le_div_iff₀ hb]
        have : 1 / (G.m : ℝ) * bODE 0.01 0.95 (Z G M k) = bODE 0.01 0.95 (Z G M k) / G.m := by ring
        linarith
      have : ((k + 1 : ℕ) : ℝ) / G.m = (k : ℝ) / G.m + 1 / G.m := by push_cast; ring
      rw [this]
      linarith

end WLM

end KIIDEdgeMatch

open KIIDEdgeMatch Classical in
theorem solution {V E : Type*} [Fintype V] [Fintype E] (G : TypeGraph V E)
    (hPM : G.HasPerfectMatching) (hLP : (1 - 0.01) * (G.nu : ℝ) ≤ G.LPstar) (M : Finset E)
    (hM : G.IsMaxMatching M) (k : ℕ) (hk : 0.05 * (G.m : ℝ) ≤ k) :
    0.1676 * (G.nu : ℝ) ≤ G.expectList k (G.w M 0.95) := by
  have hn : (0 : ℝ) < G.nu := by have := LPc.nu_pos G; exact_mod_cast this
  have hm : (0 : ℝ) < G.m := by have := ExpL.cardE_pos G; exact_mod_cast this
  rcases WLM.main G hPM hLP M hM k with h | h
  · unfold WLM.Z at h
    rw [le_div_iff₀ hn] at h
    linarith
  · exfalso
    have h1 : (0.05 : ℝ) ≤ (k : ℝ) / G.m := by rw [le_div_iff₀ hm]; linarith
    have h2 := WL.Ψ_lt (WLM.Z G M k)
    linarith
