-- Prove2me | solution 1 for ARTreeCover.Supplement.theorem_28
-- status  : ACCEPTED   (disprove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T02:39:08.48277+00:00
-- url     : https://prove2.me/submissions/f27377ba-524b-49cb-a612-ced160d1fd47

import Mathlib
import Definitions.hex_fa.hex_64.Def_ARTreeCover_WGraph
import Definitions.hex_e0.hex_2c.Def_ARTreeCover_logL
import Definitions.hex_12.hex_d9.Def_ARTreeCover_WForest
import Definitions.hex_12.hex_ef.Def_ARTreeCover_HST
import Definitions.hex_7e.hex_af.Def_ARTreeCover_Supplement_DoublingDimLE
import Definitions.hex_4d.hex_14.Def_ARTreeCover_Supplement_HighwayDimLE
import Definitions.hex_c6.hex_2d.Def_ARTreeCover_Supplement_IsAlmostRamseyTree

open scoped ENNReal
open ARTreeCover ARTreeCover.Supplement

private abbrev Cube (m : ℕ) := Fin m → Bool

private noncomputable def cube (m : ℕ) : WGraph (Cube m) where
  graph := ⊤
  w := Sym2.lift ⟨fun a b => (hammingDist a b : ℝ), fun a b => congrArg Nat.cast (hammingDist_comm a b)⟩
  w_pos := by
    intro e
    induction e using Sym2.inductionOn with
    | _ a b =>
      intro he
      have hne := ((⊤ : SimpleGraph (Cube m)).mem_edgeSet.mp he).ne
      have hp := Nat.pos_of_ne_zero (mt hammingDist_eq_zero.mp hne)
      change (0 : ℝ) < hammingDist a b
      exact_mod_cast hp

private theorem cube_distance {m : ℕ} (x y : Cube m) :
    (cube m).dist x y = ENNReal.ofReal (hammingDist x y) := by
  apply le_antisymm
  · by_cases h : x = y
    · subst y
      exact iInf_le_of_le SimpleGraph.Walk.nil (by simp [WGraph.walkWeight])
    have he : (cube m).graph.Adj x y := h
    refine iInf_le_of_le (.cons he .nil) ?_
    rw [WGraph.walkWeight, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    exact le_rfl
  refine le_iInf fun p => ?_
  induction p with
  | nil => simp [WGraph.walkWeight]
  | @cons x y z e p ih =>
    have h : (hammingDist x z : ℝ) ≤ hammingDist x y + (hammingDist y z : ℝ) := by
      exact_mod_cast hammingDist_triangle x y z
    refine (ENNReal.ofReal_le_ofReal h).trans ?_
    rw [ENNReal.ofReal_add (by positivity) (by positivity), WGraph.walkWeight,
      SimpleGraph.Walk.edges_cons,List.map_cons,List.sum_cons]
    exact add_le_add le_rfl ih

private theorem cube_dim (m : ℕ) : DoublingDimLE (cube m) m := by
  intro x r _
  refine ⟨Finset.univ, ?_, fun y _ => ⟨y,Finset.mem_univ _,by simp [cube_distance]⟩⟩
  simp [Cube, Fintype.card_fun]

private theorem cube_log (m : ℕ) (hm : 1 ≤ m) : logL (Fintype.card (Cube m)) = m := by
  simp only [Cube, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow,
    Nat.cast_ofNat, logL, Real.logb_pow]
  rw [Real.logb, div_self (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne', mul_one, max_eq_right (by exact_mod_cast hm)]

private def toggle {m : ℕ} (i : Fin m) (x : Cube m) : Cube m := Function.update x i (!x i)

private theorem toggle_twice {m : ℕ} (i : Fin m) (x : Cube m) : toggle i (toggle i x) = x := by
  funext j
  by_cases he : j = i <;> simp [toggle, Function.update_apply,he]

private theorem toggle_near {m : ℕ} (i : Fin m) (x : Cube m) : hammingDist x (toggle i x) ≤ 1 := by
  apply le_trans (Finset.card_le_card (t := {i}) ?_) (by simp)
  intro j hj
  obtain ⟨_,hne⟩ := Finset.mem_filter.mp hj
  by_contra h
  exact hne (by simp [toggle,Function.update_apply,Finset.mem_singleton.not.mp h])

private noncomputable def safe {m : ℕ} (f : Cube m → Cube m) (r k : ℕ) : Finset (Cube m) := by
  classical
  exact Finset.univ.filter fun x => ∀ y, hammingDist x y ≤ k → f x = f y ∧ hammingDist y (f y) ≤ r

private theorem safe_mem {m : ℕ} {f : Cube m → Cube m} {r k : ℕ} {x : Cube m} :
    x ∈ safe f r k ↔ ∀ y, hammingDist x y ≤ k → f x = f y ∧ hammingDist y (f y) ≤ r := by
  classical
  simp [safe]

private theorem grow_cube {m r : ℕ} (hm : 2 * r ≤ m) (f : Cube m → Cube m) (k : ℕ) :
    m * (safe f r (k+1)).card ≤ 2 * r * (safe f r k).card := by
  classical
  let A := safe f r (k+1)
  let B := safe f r k
  let plus := fun x : Cube m => Finset.univ.filter fun i => x i = f x i
  let minus := fun x : Cube m => Finset.univ.filter fun i => x i ≠ f x i
  have small : ∀ x ∈ A, m ≤ 2 * (plus x).card := by
    intro x hx
    have h := (safe_mem.mp hx x (by simp)).2
    have hsum : (plus x).card + hammingDist x (f x) = m := by
      simpa [plus, hammingDist] using
        Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i => x i = f x i)
    omega
  let changeBit := fun p : Σ _ : Cube m, Fin m => (⟨toggle p.2 p.1,p.2⟩ : Σ _ : Cube m, Fin m)
  have hinj : Function.Injective changeBit := by
    apply Function.LeftInverse.injective (g := changeBit)
    rintro ⟨x,i⟩
    simp [changeBit,toggle_twice]
  have hle : (A.sigma plus).card ≤ (B.sigma minus).card := by
    apply Finset.card_le_card_of_injOn changeBit _ hinj.injOn
    rintro ⟨x,i⟩ h
    obtain ⟨hx,hi⟩ := Finset.mem_sigma.mp h
    have hn := toggle_near i x
    have hf := (safe_mem.mp hx _ (hn.trans (by omega))).1
    apply Finset.mem_sigma.mpr
    constructor
    · apply safe_mem.mpr
      intro y hy
      have hh := safe_mem.mp hx y ((hammingDist_triangle _ _ _).trans (show
        hammingDist x (toggle i x) + hammingDist (toggle i x) y ≤ k + 1 by change hammingDist (toggle i x) y ≤ k at hy; omega))
      exact ⟨hf.symm.trans hh.1,hh.2⟩
    · have he : x i = f x i := (Finset.mem_filter.mp hi).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      change toggle i x i ≠ f (toggle i x) i
      rw [← hf, ← he]
      simp [toggle]
  have h₁ : A.card * m ≤ 2 * (A.sigma plus).card := by
    rw [Finset.card_sigma, Finset.mul_sum]
    simpa using Finset.sum_le_sum small
  have h₂ : (B.sigma minus).card ≤ B.card * r := by
    rw [Finset.card_sigma]
    have ht : ∀ x ∈ B, (minus x).card ≤ r := fun x hx => (safe_mem.mp hx x (by simp)).2
    simpa using Finset.sum_le_sum ht
  change m * A.card ≤ 2 * r * B.card
  linarith

private theorem cube_count {m r : ℕ} (hm : 2 * r ≤ m) (f : Cube m → Cube m) (k : ℕ) :
    m ^ k * (safe f r k).card ≤ (2 * r) ^ k * Fintype.card (Cube m) := by
  induction k with
  | zero => simpa using Finset.card_le_univ (safe f r 0)
  | succ k ih =>
    rw [pow_succ, mul_assoc, pow_succ']
    refine (Nat.mul_le_mul_left _ (grow_cube hm f k)).trans ?_
    rw [mul_left_comm, mul_assoc (2 * r) ((2 * r) ^ k)]
    exact Nat.mul_le_mul_left _ ih

private theorem tree_count {m r : ℕ} (hm : 2 * r ≤ m) (f : Fin 5 → Cube m → Cube m)
    (S : Finset (Cube m)) (h : ∀ x ∈ S, ∃ i, x ∈ safe (f i) r 4) :
    (m : ℝ) ^ 4 * S.card ≤ 5 * (2 * (r : ℝ)) ^ 4 * Fintype.card (Cube m) := by
  classical
  have hc : S ⊆ Finset.univ.biUnion (fun i => safe (f i) r 4) := by
    intro x hx
    obtain ⟨i,hi⟩ := h x hx
    exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hi⟩
  have hh := (Finset.card_le_card hc).trans Finset.card_biUnion_le
  have hb : m ^ 4 * S.card ≤ (5 * (2 * r) ^ 4) * Fintype.card (Cube m) := by
    refine (Nat.mul_le_mul_left (m ^ 4) hh).trans ?_
    rw [Finset.mul_sum]
    simpa [mul_assoc] using (Finset.sum_le_sum (s := Finset.univ) (fun i _ => cube_count hm (f i) 4))
  exact_mod_cast hb

section Routes
variable {V : Type} (G : WGraph V)

private def Route (U : Set V) (a b : V) (r : ℝ≥0∞) : Prop :=
  ∃ p : G.graph.Walk a b, (∀ x ∈ p.support, x ∈ U) ∧ G.walkWeight p ≤ r

private theorem route_min [Fintype V] {U : Set V} {a b : V} {r : ℝ≥0∞}
    (h : G.distIn U a b ≤ r) (hr : r ≠ ∞) : Route G U a b r := by
  classical
  let P := Finset.univ.filter fun p : G.graph.Path a b => ∀ x ∈ p.val.support, x ∈ U
  have mem : ∀ p : G.graph.Walk a b, (∀ x ∈ p.support, x ∈ U) → p.toPath ∈ P := by
    intro p hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x hx => hp x (p.support_toPath_subset_support hx)⟩
  have hn : P.Nonempty := by
    by_contra he
    have htop : ∞ ≤ G.distIn U a b := le_iInf fun p => le_iInf fun hp => (he ⟨_, mem p hp⟩).elim
    exact hr (top_unique (htop.trans h))
  obtain ⟨p, hp, hmin⟩ := P.exists_min_image (fun p => G.walkWeight p.val) hn
  refine ⟨p.val, (Finset.mem_filter.mp hp).2, le_trans ?_ h⟩
  refine le_iInf fun q => le_iInf fun hq => (hmin _ (mem q hq)).trans ?_
  exact (q.edges_bypass_sublist_edges.map (fun e => ENNReal.ofReal (G.w e))).sum_le_sum
    (fun _ _ => bot_le)

private theorem graph_self (x : V) : G.dist x x = 0 := by
  exact le_antisymm (iInf_le_of_le SimpleGraph.Walk.nil (by simp [WGraph.walkWeight])) (bot_le)

end Routes

section MetricFacts
variable {V : Type} (G : WGraph V)

private theorem graph_symm (x y : V) : G.dist x y = G.dist y x := by
  have aux : ∀ a b, G.dist a b ≤ G.dist b a := by
    intro a b
    refine le_iInf fun p => iInf_le_of_le p.reverse ?_
    simp [WGraph.walkWeight]
  exact le_antisymm (aux x y) (aux y x)

private theorem graph_triangle (x y z : V) : G.dist x z ≤ G.dist x y + G.dist y z := by
  unfold WGraph.dist
  rw [ENNReal.iInf_add]
  refine le_iInf fun p => ?_
  rw [ENNReal.add_iInf]
  refine le_iInf fun q => iInf_le_of_le (p.append q) ?_
  simp [WGraph.walkWeight]

end MetricFacts

section
open SimpleGraph
variable {V : Type} [Fintype V] (G : WGraph V)
private theorem weight_fin {x y : V} (p : G.graph.Walk x y) : G.walkWeight p ≠ ∞ := by
  induction p with
  | nil => simp [WGraph.walkWeight]
  | cons _ _ ih => simpa [WGraph.walkWeight, ENNReal.add_eq_top] using ih

private def component (U : Set V) (x : V) : Set V :=
  {y | ∃ p : G.graph.Walk x y, ∀ z ∈ p.support, z ∈ U}

private theorem comp_sub (U : Set V) (x : V) : component G U x ⊆ U := by
  rintro y ⟨p,hp⟩
  exact hp _ p.end_mem_support

private theorem comp_eq {U : Set V} {x y a : V} (hx : a ∈ component G U x) (hy : a ∈ component G U y) :
    component G U x = component G U y := by
  have aux : ∀ x y, a ∈ component G U x → a ∈ component G U y → component G U x ⊆ component G U y := by
    rintro x y ⟨p,hp⟩ ⟨q,hq⟩ z ⟨r,hr⟩
    refine ⟨q.append (p.reverse.append r), ?_⟩
    intro b hb
    rw [Walk.mem_support_append_iff, Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at hb
    exact hb.elim (hq b) (fun h => h.elim (hp b) (hr b))
  exact Set.Subset.antisymm (aux _ _ hx hy) (aux _ _ hy hx)

end

private theorem graph_min {V : Type} [Fintype V] (G : WGraph V) {x y : V} {d : ℝ≥0∞}
    (h : G.dist x y ≤ d) (hd : d ≠ ∞) : ∃ p : G.graph.Walk x y, G.walkWeight p ≤ d := by
  have hall : G.distIn Set.univ x y ≤ d := by simpa [WGraph.distIn, WGraph.dist] using h
  obtain ⟨p, _, hp⟩ := route_min G hall hd
  exact ⟨p, hp⟩

open SimpleGraph
private theorem spanning_bound {V : Type} (G : WGraph V) (A : WForest V) (h : A.IsSpanning G)
    (u v : V) : G.dist u v ≤ A.dist u v := by
  refine le_iInf fun p => iInf_le_of_le (p.mapLe h.1) ?_
  rw [WGraph.walkWeight, Walk.edges_mapLe_eq_edges, List.map_congr_left (l := p.edges)
    (fun e he => h.2 e (p.edges_subset_edgeSet he))]

section Depth
open SimpleGraph
variable {V : Type} [Fintype V] (H : WGraph V)

private theorem exact_path (ha : H.graph.IsAcyclic) {x y : V} (p : H.graph.Walk x y) (hp : p.IsPath) :
    H.dist x y = H.walkWeight p := by
  classical
  refine le_antisymm (iInf_le _ p) (le_iInf fun q => ?_)
  have hq : (⟨p,hp⟩ : H.graph.Path x y) = q.toPath := (ha.subsingleton_path x y).elim _ _
  have he : p = q.toPath.val := congrArg Subtype.val hq
  rw [he]
  exact (q.edges_bypass_sublist_edges.map (fun e => ENNReal.ofReal (H.w e))).sum_le_sum
    (fun _ _ => bot_le)

private theorem depth_fin (hc : H.graph.Preconnected) (x y : V) : H.dist x y ≠ ∞ := by
  obtain ⟨p⟩ := hc x y
  exact ((iInf_le _ p).trans_lt (lt_top_iff_ne_top.mpr (weight_fin H p))).ne

private theorem real_triangle (hc : H.graph.Preconnected) (x y z : V) :
    (H.dist x z).toReal ≤ (H.dist x y).toReal + (H.dist y z).toReal := by
  rw [← ENNReal.toReal_add (depth_fin H hc _ _) (depth_fin H hc _ _)]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨depth_fin H hc _ _,depth_fin H hc _ _⟩)
    (graph_triangle H x y z)

private theorem min_depth (ha : H.graph.IsAcyclic) (hc : H.graph.Preconnected) (root : V) :
    ∃ rep : Set V → V, ∀ (U : Set V) (x : V), x ∈ U →
      let C := component H U x
      rep C ∈ U ∧ (H.dist root (rep C)).toReal + (H.dist (rep C) x).toReal ≤ (H.dist root x).toReal := by
  classical
  let _ : Nonempty V := ⟨root⟩
  choose P hp using fun z => (hc root z).exists_isPath
  let depth := fun z => (P z).length
  have hex : ∀ C : Set V, C.Nonempty → ∃ z ∈ C, ∀ u ∈ C, depth z ≤ depth u := by
    intro C hn
    obtain ⟨z,hz,hmin⟩ := C.toFinset.exists_min_image depth (by simpa using hn)
    exact ⟨z,by simpa using hz,fun u hu => hmin u (by simpa using hu)⟩
  choose! rep hrep hmin using hex
  refine ⟨rep, ?_⟩
  intro U x hx C
  have hn : C.Nonempty := ⟨x,Walk.nil,by simpa using hx⟩
  let z := rep C
  have hz : z ∈ C := hrep C hn
  refine ⟨comp_sub H _ _ hz, ?_⟩
  obtain ⟨q,hq⟩ := hz
  let v := q.reverse.toPath.val
  have hv : v.IsPath := q.reverse.toPath.property
  have hu : ∀ y ∈ v.support, y ∈ U := fun y hy =>
    hq y (by simpa using q.reverse.support_toPath_subset_support hy)
  have hcross : ∀ y ∈ (P z).support, y ∈ v.support → y = z := by
    intro y hy hy'
    by_contra he
    have hmem : y ∈ C := by
      have hq' : y ∈ q.support := by simpa using q.reverse.support_toPath_subset_support hy'
      exact ⟨q.takeUntil y hq',fun u hu => hq _ (q.support_takeUntil_subset_support hq' hu)⟩
    have hlen := hmin C hn y hmem
    have heq : P y = (P z).takeUntil y hy := congrArg Subtype.val
      ((ha.subsingleton_path root y).elim ⟨P y,hp y⟩ ⟨_,(hp z).takeUntil hy⟩)
    change (P z).length ≤ (P y).length at hlen
    rw [heq] at hlen
    exact (Walk.length_takeUntil_lt_length hy he).not_ge hlen
  have happ : ((P z).append v).IsPath := by
    rw [Walk.isPath_def, Walk.support_append,List.nodup_append]
    refine ⟨(hp z).support_nodup,hv.support_nodup.tail,?_⟩
    intro a ha b hb hab
    subst b
    have he := hcross a ha (List.mem_of_mem_tail hb)
    subst a
    have hnot : z ∉ v.support.tail := by
      have hlist : z :: v.support.tail = v.support := by
        simpa only [v.head_support] using List.cons_head_tail (show v.support ≠ [] by simp)
      exact List.Nodup.notMem (hlist.symm ▸ hv.support_nodup)
    exact hnot hb
  have he : H.dist root x = H.dist root z + H.walkWeight v := by
    rw [exact_path H ha _ happ, exact_path H ha _ (hp z)]
    simp [WGraph.walkWeight]
  rw [he, ENNReal.toReal_add (depth_fin H hc _ _) (weight_fin H v)]
  exact add_le_add le_rfl (ENNReal.toReal_mono (weight_fin H v) (iInf_le _ v))

private theorem forest_bands (ha : H.graph.IsAcyclic) (hc : H.graph.Preconnected) (root : V)
    (R : ℝ) (hr : 0 < R) :
    ∃ f : Fin 5 → V → V, ∀ x, ∃ i, ∀ y, H.dist x y ≤ ENNReal.ofReal R →
      f i x = f i y ∧ H.dist y (f i y) ≤ ENNReal.ofReal (4 * R) := by
  classical
  let d := fun x => (H.dist root x).toReal
  let band := fun j : ℤ => {x : V | |d x - j * R| ≤ 2 * R}
  obtain ⟨rep,hrep⟩ := min_depth H ha hc root
  let usable := fun (i : Fin 5) (x : V) (j : ℤ) => j % 5 = i.val ∧ x ∈ band j
  have hex : ∀ i x, (∃ j, usable i x j) → ∃ j, usable i x j := fun _ _ h => h
  choose! idx hi using hex
  have unique : ∀ i x j, usable i x j → idx i x = j := by
    intro i x j hj
    obtain ⟨hmod,hx⟩ := hi i x ⟨j,hj⟩
    obtain ⟨hjmod,hy⟩ := hj
    have h₁ := abs_le.mp (show |d x - (idx i x : ℝ) * R| ≤ 2 * R from hx)
    have h₂ := abs_le.mp (show |d x - (j : ℝ) * R| ≤ 2 * R from hy)
    have h₃ : (idx i x : ℝ) ≤ j + 4 :=
      le_of_mul_le_mul_right (by linarith) hr
    have h₄ : (j : ℝ) ≤ idx i x + 4 :=
      le_of_mul_le_mul_right (by linarith) hr
    have h₅ : idx i x ≤ j + 4 := by exact_mod_cast h₃
    have h₆ : j ≤ idx i x + 4 := by exact_mod_cast h₄
    omega
  let f := fun i x => rep (component H (band (idx i x)) x)
  refine ⟨f, ?_⟩
  intro x
  let j := ⌊d x / R⌋
  let i : Fin 5 := ⟨(j % 5).toNat, by omega⟩
  have hmod : j % 5 = i.val := by unfold i; simp only; omega
  have h₁ : (j : ℝ) * R ≤ d x := (le_div_iff₀ hr).mp (Int.floor_le _)
  have h₂ : d x < ((j : ℝ) + 1) * R := (div_lt_iff₀ hr).mp (Int.lt_floor_add_one _)
  have hmem : ∀ y, H.dist x y ≤ ENNReal.ofReal R → y ∈ band j := by
    intro y hxy
    have hdist := (ENNReal.le_ofReal_iff_toReal_le (depth_fin H hc x y) hr.le).mp hxy
    have hu : d y ≤ d x + (H.dist x y).toReal := real_triangle H hc root x y
    have hv : d x ≤ d y + (H.dist x y).toReal := by rw [graph_symm H x y]; exact real_triangle H hc root y x
    change |d y - (j : ℝ) * R| ≤ 2 * R
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hx : x ∈ band j := hmem x (by simp [graph_self])
  refine ⟨i, ?_⟩
  intro y hxy
  have hy := hmem _ hxy
  have he : component H (band j) x = component H (band j) y := by
    obtain ⟨p,hp⟩ := graph_min H hxy ENNReal.ofReal_ne_top
    refine comp_eq H (a := y) ⟨p,?_⟩ ⟨.nil, by simpa using hy⟩
    intro z hz
    apply hmem
    have h := congrArg H.walkWeight (p.take_spec hz)
    simp only [WGraph.walkWeight,Walk.edges_append,List.map_append,List.sum_append] at h
    exact iInf_le_of_le (p.takeUntil z hz) (((le_add_right le_rfl).trans_eq h).trans hp)
  unfold f
  rw [unique i x j ⟨hmod,hx⟩, unique i y j ⟨hmod,hy⟩,he]
  refine ⟨rfl,?_⟩
  let z := rep (component H (band j) y)
  obtain ⟨hz,hcost⟩ := hrep (band j) y hy
  rw [graph_symm H y z]
  apply (ENNReal.le_ofReal_iff_toReal_le (depth_fin H hc _ _) (by positivity)).mpr
  have hz' := abs_le.mp (show |d z - j * R| ≤ 2 * R from hz)
  have hy' := abs_le.mp (show |d y - j * R| ≤ 2 * R from hy)
  change d z + (H.dist z y).toReal ≤ d y at hcost
  change (H.dist z y).toReal ≤ _
  linarith

end Depth

theorem solution : ¬ (
    ∃ C : ℝ, 0 < C ∧
      ∀ (V : Type) [Fintype V] (G : WGraph V) (k : ℕ) (Δ ε : ℝ),
        1 ≤ k → 0 < Δ → 0 < ε → G.graph.Connected →
        (∀ d : ℝ, DoublingDimLE G d →
          ((∃ T : WForest V, T.IsSpanning G ∧ IsAlmostRamseyTree G T Δ ((Fintype.card V : ℝ) / (C * (max 1 d) ^ ((1 : ℝ) / k) * logL (Fintype.card V))) (C * k)) ∧
            (∃ H : HST V, IsAlmostRamseyHST G H Δ ((Fintype.card V : ℝ) / (C * (max 1 d) ^ ((1 : ℝ) / k) * logL (Fintype.card V))) (C * k)))) ∧
        (∀ h : ℕ, HighwayDimLE G ε h →
          (ε ≤ 1 →
            ((∃ T : WForest V, T.IsSpanning G ∧ IsAlmostRamseyTree G T Δ ((Fintype.card V : ℝ) / (C * (max 1 (h : ℝ)) ^ 2)) (C / ε)) ∧
            (∃ H : HST V, IsAlmostRamseyHST G H Δ ((Fintype.card V : ℝ) / (C * (max 1 (h : ℝ)) ^ 2)) (C / ε)))) ∧
          ((∃ T : WForest V, T.IsSpanning G ∧ IsAlmostRamseyTree G T Δ ((Fintype.card V : ℝ) / (C * (max 1 (h : ℝ)) ^ ((1 : ℝ) / k) * logL (Fintype.card V))) (C * k)) ∧
            (∃ H : HST V, IsAlmostRamseyHST G H Δ ((Fintype.card V : ℝ) / (C * (max 1 (h : ℝ)) ^ ((1 : ℝ) / k) * logL (Fintype.card V))) (C * k))))) := by
  classical
  rintro ⟨C,hC,h⟩
  let r := ⌈4 * (C * 4)⌉₊
  obtain ⟨m,hm⟩ := exists_nat_gt (1 + 2 * (r : ℝ) + 5 * C * (2 * r) ^ 4)
  have ht : 5 * C * (2 * r) ^ 4 < (m : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) r]
  have hr : 2 * r ≤ m := by
    have : 2 * (r : ℝ) ≤ m := by linarith [show (0 : ℝ) ≤ 5 * C * (2 * r) ^ 4 by positivity]
    exact_mod_cast this
  have hp : (1 : ℝ) ≤ m := by
    linarith [Nat.cast_nonneg (α := ℝ) r,show (0 : ℝ) ≤ 5 * C * (2 * r) ^ 4 by positivity]
  have hp' : 1 ≤ m := by exact_mod_cast hp
  have hconn : (cube m).graph.Connected := SimpleGraph.connected_top
  obtain ⟨hd,_⟩ := h (Cube m) (cube m) 1 4 1 le_rfl (by norm_num) one_pos hconn
  obtain ⟨⟨T,hspan,hpre,S,hs,hgood⟩,_⟩ := hd m (cube_dim m)
  rw [cube_log m hp',max_eq_right hp,Nat.cast_one,div_one,Real.rpow_one] at hs
  have hs' := (div_le_iff₀ (show 0 < C * (m : ℝ) * m by positivity)).mp hs
  let H : WGraph (Cube m) := ⟨T.graph,(cube m).w,fun e he =>
    (cube m).w_pos _ (SimpleGraph.edgeSet_mono hspan.1 he)⟩
  have hdist : ∀ x y, H.dist x y = T.dist x y := by
    intro x y
    apply iInf_congr
    intro p
    unfold WGraph.walkWeight
    exact congrArg List.sum (List.map_congr_left (fun e he => (hspan.2 e (p.edges_subset_edgeSet he)).symm))
  obtain ⟨f,hf⟩ := forest_bands H T.acyclic hpre (fun _ => false) (C * 4) (by positivity)
  have hsafe : ∀ x ∈ S, ∃ i, x ∈ safe (f i) r 4 := by
    intro x hx
    obtain ⟨i,hi⟩ := hf x
    refine ⟨i,safe_mem.mpr ?_⟩
    intro y hy
    have hh := (hgood x hx y (by rw [cube_distance]; exact ENNReal.ofReal_le_ofReal (by exact_mod_cast hy))).2
    rw [Nat.cast_one,mul_one,← hdist] at hh
    obtain ⟨h₁,h₂⟩ := hi y hh
    refine ⟨h₁,?_⟩
    rw [hdist] at h₂
    have hle := (spanning_bound (cube m) T hspan y (f i y)).trans h₂
    rw [cube_distance] at hle
    have hw := ((ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hle).trans (Nat.le_ceil _)
    exact_mod_cast hw
  have hc := tree_count hr f S hsafe
  have hn : 0 < (Fintype.card (Cube m) : ℝ) := by positivity
  have h₁ := mul_le_mul_of_nonneg_left hs' (show 0 ≤ (m : ℝ) ^ 4 by positivity)
  have h₂ := mul_le_mul_of_nonneg_right hc (show 0 ≤ C * (m : ℝ) * m by positivity)
  have h₃ : 5 * C * (2 * r) ^ 4 < (m : ℝ) ^ 2 := ht.trans_le (by nlinarith)
  linarith only [h₁,h₂,mul_lt_mul_of_pos_right h₃ (show 0 < (m : ℝ) ^ 2 * Fintype.card (Cube m) by positivity)]
