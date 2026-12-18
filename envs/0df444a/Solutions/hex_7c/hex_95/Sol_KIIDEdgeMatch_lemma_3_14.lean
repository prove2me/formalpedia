-- Prove2me | solution 1 for KIIDEdgeMatch.lemma_3_14
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T06:06:33.491637+00:00
-- url     : https://prove2.me/submissions/c7674b9f-75c4-44d4-99ed-40e7c21fce4f

import Mathlib
import Definitions.hex_85.hex_83.Def_KIIDEdgeMatch_Analysis_Notation

namespace KIIDEdgeMatch
open Classical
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
namespace L314

set_option linter.unusedSectionVars false
variable {V E : Type*} [Fintype V] [Fintype E] (G : TypeGraph V E)

theorem nu_le_card (M : Finset E) (hM : G.IsMaxMatching M) : G.nu ≤ M.card := by
  unfold TypeGraph.nu
  refine Finset.sup_le fun M' hM' => ?_
  have := hM.2 M' (Finset.mem_filter.mp hM').2
  simpa using this

theorem card_M (M : Finset E) (hM : G.IsMaxMatching M) : M.card = G.nu :=
  le_antisymm (LPc.card_le_nu G M hM.1) (nu_le_card G M hM)

/-- Weighted double counting. -/
theorem double_count_w (F : Finset E) (U : Finset V) (y : E → ℝ) :
    ∑ u ∈ U, ∑ e ∈ F.filter (fun e => u ∈ G.ends e), y e =
      ∑ e ∈ F, y e * ((U.filter fun u => u ∈ G.ends e).card : ℝ) := by
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; ring

theorem mem_vset (M : Finset E) (v : V) : v ∈ LPc.vset G M ↔ v ∈ G.verts M := by
  simp [LPc.vset]

theorem mem_Ehat (M : Finset E) (e : E) :
    e ∈ G.Ehat M ↔ ∀ v ∈ G.ends e, v ∈ LPc.vset G M := by
  unfold TypeGraph.Ehat
  rw [Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, TypeGraph.Vhat, mem_vset]

theorem c_hat (M : Finset E) (e : E) (he : e ∈ G.Ehat M) :
    ((LPc.vset G M).filter fun u => u ∈ G.ends e).card = 2 := by
  rw [mem_Ehat] at he
  have : (LPc.vset G M).filter (fun u => u ∈ G.ends e) = (G.ends e).toFinset := by
    ext v; simp only [Finset.mem_filter, Sym2.mem_toFinset]
    exact ⟨fun h => h.2, fun h => ⟨he v h, h⟩⟩
  rw [this, LPc.card_ends]

/-- A maximum matching meets every edge type. -/
theorem meets (M : Finset E) (hM : G.IsMaxMatching M) (e : E) :
    ∃ v ∈ G.ends e, v ∈ G.verts M := by
  by_contra h
  push_neg at h
  have heM : e ∉ M := by
    intro he
    obtain ⟨v, hv⟩ := LPc.exists_mem_ends G e
    exact h v hv ⟨e, he, hv⟩
  have hmat : EdmondsMatching65.Polyhedron.IsMatching G.toGraph (insert e M) := by
    intro a ha b hb hab v hva hvb
    rw [Finset.mem_insert] at ha hb
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · exact hab rfl
    · exact h v hva ⟨b, hb, hvb⟩
    · exact h v hvb ⟨a, ha, hva⟩
    · exact hM.1 a ha b hb hab v hva hvb
  have h1 := hM.2 _ hmat
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h1
  rw [Finset.card_insert_of_notMem heM] at h1
  push_cast at h1
  linarith

theorem c_bar (M : Finset E) (hM : G.IsMaxMatching M) (e : E) (he : e ∈ G.Ebar M) :
    ((LPc.vset G M).filter fun u => u ∈ G.ends e).card = 1 := by
  simp only [TypeGraph.Ebar, Finset.mem_sdiff, Finset.mem_univ, true_and, mem_Ehat] at he
  push_neg at he
  obtain ⟨v, hv, hvU⟩ := he
  obtain ⟨w, hw, hwM⟩ := meets G M hM e
  have hsub : (LPc.vset G M).filter (fun u => u ∈ G.ends e) ⊂ (G.ends e).toFinset := by
    rw [Finset.ssubset_iff_of_subset]
    · exact ⟨v, (Sym2.mem_toFinset).mpr hv, fun h => hvU (Finset.mem_filter.mp h).1⟩
    · intro u hu; exact (Sym2.mem_toFinset).mpr (Finset.mem_filter.mp hu).2
  have hlt := Finset.card_lt_card hsub
  rw [LPc.card_ends] at hlt
  have hpos : 0 < ((LPc.vset G M).filter fun u => u ∈ G.ends e).card :=
    Finset.card_pos.mpr ⟨w, Finset.mem_filter.mpr ⟨(mem_vset G M w).mpr hwM, hw⟩⟩
  omega

theorem sum_c (M : Finset E) (hM : G.IsMaxMatching M) (F : Finset E) (y : E → ℝ) :
    ∑ e ∈ F, y e * ((((LPc.vset G M).filter fun u => u ∈ G.ends e).card : ℕ) : ℝ) =
      2 * ∑ e ∈ F ∩ G.Ehat M, y e + ∑ e ∈ F ∩ G.Ebar M, y e := by
  rw [← Finset.sum_filter_add_sum_filter_not F (fun e => e ∈ G.Ehat M)]
  have h1 : F.filter (fun e => e ∈ G.Ehat M) = F ∩ G.Ehat M := Finset.filter_mem_eq_inter
  have h2 : F.filter (fun e => ¬ e ∈ G.Ehat M) = F ∩ G.Ebar M := by
    ext e; simp [TypeGraph.Ebar]
  rw [h1, h2, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun e he => ?_
    rw [c_hat G M e (Finset.mem_inter.mp he).2]; push_cast; ring
  · refine Finset.sum_congr rfl fun e he => ?_
    rw [c_bar G M hM e (Finset.mem_inter.mp he).2]; push_cast; ring

theorem x_le (x : E → ℝ) (hx : G.IsLPFeasible x) (e : E) : x e ≤ 1 - 1 / Real.exp 1 := by
  obtain ⟨u, hu⟩ := LPc.exists_mem_ends G e
  have := hx.1 u {e} (by
    intro f hf; rw [Finset.mem_singleton] at hf; subst hf
    simp [TypeGraph.incident, hu])
  simp only [Finset.sum_singleton, Finset.card_singleton, Nat.cast_one] at this
  rw [Real.exp_neg, ← one_div] at this
  exact this

theorem main (M : Finset E) (hM : G.IsMaxMatching M) (x : E → ℝ) (hx : G.IsLPFeasible x)
    (K : List E) :
    ∑ e ∈ G.freeEdges K, x e ≤
      (G.nu : ℝ) * (1 - Real.exp (-((2 * ((G.freeEdges K ∩ G.Ehat M).card : ℝ) +
          ((G.freeEdges K ∩ G.Ebar M).card : ℝ)) / (2 * G.nu)))) +
        (1 - 1 / Real.exp 1) * ((G.freeEdges K ∩ G.Ebar M).card : ℝ) / 2 := by
  set F := G.freeEdges K
  set U := LPc.vset G M with hUdef
  have hU : U.card = 2 * G.nu := by rw [hUdef, LPc.card_vset G M hM.1, card_M G M hM]
  have hn : (1 : ℝ) ≤ G.nu := by exact_mod_cast LPc.nu_pos G
  have hUne : U.Nonempty := by
    rw [← Finset.card_pos, hU]; have := LPc.nu_pos G; omega
  have hUR : (U.card : ℝ) = 2 * (G.nu : ℝ) := by rw [hU]; push_cast; ring
  -- Σ_u Σ_{E(u) ∩ F} x = 2 Σ_{F∩Ê} x + Σ_{F∩Ē} x
  have hdx := double_count_w G F U x
  rw [sum_c G M hM F x] at hdx
  have hd1 := double_count_w G F U (fun _ => (1 : ℝ))
  rw [sum_c G M hM F (fun _ => (1 : ℝ))] at hd1
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hd1
  have hcon : ∑ u ∈ U, ∑ e ∈ F.filter (fun e => u ∈ G.ends e), x e ≤
      ∑ u ∈ U, (1 - Real.exp (-((F.filter fun e => u ∈ G.ends e).card : ℝ))) := by
    refine Finset.sum_le_sum fun u _ => hx.1 u _ ?_
    intro e he
    simp only [Finset.mem_filter] at he
    simp only [TypeGraph.incident, Finset.mem_filter, Finset.mem_univ, true_and]
    exact he.2
  have hj := LPc.claim34_finset U hUne (fun u => ((F.filter fun e => u ∈ G.ends e).card : ℝ))
  rw [hd1, hUR] at hj
  have hsplit : ∑ e ∈ F, x e = ∑ e ∈ F ∩ G.Ehat M, x e + ∑ e ∈ F ∩ G.Ebar M, x e := by
    rw [← Finset.sum_filter_add_sum_filter_not F (fun e => e ∈ G.Ehat M)]
    have h1 : F.filter (fun e => e ∈ G.Ehat M) = F ∩ G.Ehat M := Finset.filter_mem_eq_inter
    have h2 : F.filter (fun e => ¬ e ∈ G.Ehat M) = F ∩ G.Ebar M := by
      ext e; simp [TypeGraph.Ebar]
    rw [h1, h2]
  have hbar : ∑ e ∈ F ∩ G.Ebar M, x e ≤ (1 - 1 / Real.exp 1) * ((F ∩ G.Ebar M).card : ℝ) := by
    calc ∑ e ∈ F ∩ G.Ebar M, x e ≤ ∑ _e ∈ F ∩ G.Ebar M, (1 - 1 / Real.exp 1) :=
          Finset.sum_le_sum fun e _ => x_le G x hx e
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; ring
  have harg : (2 * ((F ∩ G.Ehat M).card : ℝ) + ((F ∩ G.Ebar M).card : ℝ)) / (2 * (G.nu : ℝ)) =
      (2 * ∑ e ∈ F ∩ G.Ehat M, (1 : ℝ) + ∑ e ∈ F ∩ G.Ebar M, (1 : ℝ)) / (2 * (G.nu : ℝ)) := by
    simp
  rw [harg]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hj ⊢
  nlinarith

end L314

end KIIDEdgeMatch

open KIIDEdgeMatch Classical in
theorem solution {V E : Type*} [Fintype V] [Fintype E] (G : TypeGraph V E) (M : Finset E)
    (hM : G.IsMaxMatching M) (x : E → ℝ) (hx : G.IsLPFeasible x) (K : List E) :
    ∑ e ∈ G.freeEdges K, x e ≤
      (G.nu : ℝ) * (1 - Real.exp (-((2 * ((G.freeEdges K ∩ G.Ehat M).card : ℝ) +
          ((G.freeEdges K ∩ G.Ebar M).card : ℝ)) / (2 * G.nu)))) +
        (1 - 1 / Real.exp 1) * ((G.freeEdges K ∩ G.Ebar M).card : ℝ) / 2 :=
  L314.main G M hM x hx K
