-- Prove2me | solution 1 for ARTreeCover.Supplement.theorem_23
-- status  : ACCEPTED   (disprove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T02:39:07.369772+00:00
-- url     : https://prove2.me/submissions/f7f9c10a-35df-4845-a80e-5ae1c48ab726

import Mathlib
import Definitions.hex_fa.hex_64.Def_ARTreeCover_WGraph
import Definitions.hex_e0.hex_2c.Def_ARTreeCover_logL
import Definitions.hex_12.hex_d9.Def_ARTreeCover_WForest
import Definitions.hex_12.hex_ef.Def_ARTreeCover_HST
import Definitions.hex_2a.hex_31.Def_ARTreeCover_IsForestCover
import Definitions.hex_3d.hex_87.Def_ARTreeCover_IsHSTCover
import Definitions.hex_7e.hex_af.Def_ARTreeCover_Supplement_DoublingDimLE
import Definitions.hex_4d.hex_14.Def_ARTreeCover_Supplement_HighwayDimLE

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

private theorem cube_obstruction {m r s : ℕ} (hm : 2 * r ≤ m) (f : Fin s → Cube m → Cube m)
    (h : ∀ x, ∃ i, x ∈ safe (f i) r 4) : (m : ℝ) ^ 4 ≤ s * (2 * (r : ℝ)) ^ 4 := by
  classical
  have hc : (Finset.univ : Finset (Cube m)) ⊆ Finset.univ.biUnion (fun i => safe (f i) r 4) := by
    intro x _
    obtain ⟨i,hi⟩ := h x
    exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hi⟩
  have hh := (Finset.card_le_card hc).trans Finset.card_biUnion_le
  rw [Finset.card_univ] at hh
  have hb : m ^ 4 * Fintype.card (Cube m) ≤ (s * (2 * r) ^ 4) * Fintype.card (Cube m) := by
    refine (Nat.mul_le_mul_left (m ^ 4) hh).trans ?_
    rw [Finset.mul_sum]
    simpa [mul_assoc] using (Finset.sum_le_sum (s := Finset.univ) (fun i _ => cube_count hm (f i) 4))
  exact_mod_cast Nat.le_of_mul_le_mul_right hb Fintype.card_pos

private theorem cube_contradiction {m r s : ℕ} {C : ℝ} (ht : C * (2 * r) ^ 4 < m)
    (hm : 2 * r ≤ m) (hp : 1 ≤ m) (hs : (s : ℝ) ≤ C * (m : ℝ) ^ 3)
    (f : Fin s → Cube m → Cube m) (h : ∀ x, ∃ i, x ∈ safe (f i) r 4) : False := by
  have hp' : 0 < (m : ℝ) := by positivity
  have := (cube_obstruction hm f h).trans (mul_le_mul_of_nonneg_right hs (by positivity))
  linarith only [this, mul_lt_mul_of_pos_right ht (pow_pos hp' 3)]

private theorem all_ultra {V : Type} (H : HST V) (x y z : V) : H.ρ x z ≤ max (H.ρ x y) (H.ρ y z) := by
  by_cases hx : x ∈ H.leaves
  · by_cases hy : y ∈ H.leaves
    · by_cases hz : z ∈ H.leaves
      · exact H.ultra x hx y hy z hz
      rw [H.off y z (Or.inr hz), max_eq_right le_top]
      exact le_top
    rw [H.off x y (Or.inr hy), max_eq_left le_top]
    exact le_top
  rw [H.off x y (Or.inl hx), max_eq_left le_top]
  exact le_top

theorem solution : ¬ (
    ∃ C : ℝ, 0 < C ∧
      ∀ (V : Type) [Fintype V] (G : WGraph V) (k : ℕ) (ε : ℝ),
        1 ≤ k → 0 < ε → ε ≤ 1 → G.graph.Connected →
        (∀ d : ℝ, DoublingDimLE G d →
          ((∃ m : ℕ, (m : ℝ) ≤ C * (max 1 d) ^ ((1 : ℝ) / k) * logL (Fintype.card V) ^ 2 ∧ ∃ T : Fin m → WForest V,
              (∀ i, (T i).graph.IsTree ∧ (T i).IsSpanning G) ∧
              IsForestCover G T ∧
              ForestStretchLE G T (C * k) ∧
              ForestAlmostRamsey G T (C * k)) ∧
            (∃ m : ℕ, (m : ℝ) ≤ C * (max 1 d) ^ ((1 : ℝ) / k) * logL (Fintype.card V) ^ 2 ∧ ∃ H : Fin m → HST V,
              IsHSTCover G H ∧
              HSTStretchLE G H (C * k) ∧
              HSTAlmostRamsey G H (C * k)))) ∧
        (∀ h : ℕ, HighwayDimLE G ε h →
          ((∃ m : ℕ, (m : ℝ) ≤ C * (max 1 (h : ℝ)) ^ 2 * logL (Fintype.card V) ∧ ∃ T : Fin m → WForest V,
              (∀ i, (T i).graph.IsTree ∧ (T i).IsSpanning G) ∧
              IsForestCover G T ∧
              ForestStretchLE G T (C / ε) ∧
              ForestAlmostRamsey G T (C / ε)) ∧
            (∃ m : ℕ, (m : ℝ) ≤ C * (max 1 (h : ℝ)) ^ 2 * logL (Fintype.card V) ∧ ∃ H : Fin m → HST V,
              IsHSTCover G H ∧
              HSTStretchLE G H (C / ε) ∧
              HSTAlmostRamsey G H (C / ε))) ∧
          ((∃ m : ℕ, (m : ℝ) ≤ C * (max 1 (h : ℝ)) ^ ((1 : ℝ) / k) * logL (Fintype.card V) ^ 2 ∧ ∃ T : Fin m → WForest V,
              (∀ i, (T i).graph.IsTree ∧ (T i).IsSpanning G) ∧
              IsForestCover G T ∧
              ForestStretchLE G T (C * k) ∧
              ForestAlmostRamsey G T (C * k)) ∧
            (∃ m : ℕ, (m : ℝ) ≤ C * (max 1 (h : ℝ)) ^ ((1 : ℝ) / k) * logL (Fintype.card V) ^ 2 ∧ ∃ H : Fin m → HST V,
              IsHSTCover G H ∧
              HSTStretchLE G H (C * k) ∧
              HSTAlmostRamsey G H (C * k))))) := by
  classical
  rintro ⟨C,hC,h⟩
  let r := ⌈C * 4⌉₊
  obtain ⟨m,hm⟩ := exists_nat_gt (1 + 2 * (r : ℝ) + C * (2 * r) ^ 4)
  have ht : C * (2 * r) ^ 4 < (m : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) r]
  have hr : 2 * r ≤ m := by
    have : 2 * (r : ℝ) ≤ m := by linarith [show (0 : ℝ) ≤ C * (2 * r) ^ 4 by positivity]
    exact_mod_cast this
  have hp : (1 : ℝ) ≤ m := by
    linarith [Nat.cast_nonneg (α := ℝ) r,show (0 : ℝ) ≤ C * (2 * r) ^ 4 by positivity]
  have hp' : 1 ≤ m := by exact_mod_cast hp
  have hconn : (cube m).graph.Connected := SimpleGraph.connected_top
  obtain ⟨hd,_⟩ := h (Cube m) (cube m) 1 1 le_rfl one_pos le_rfl hconn
  obtain ⟨_,s,hs,H,hdom,_,hram⟩ := hd m (cube_dim m)
  rw [cube_log m hp', max_eq_right hp, Nat.cast_one, div_one, Real.rpow_one] at hs
  have hs' : (s : ℝ) ≤ C * (m : ℝ) ^ 3 := hs.trans_eq (by ring)
  let R := ENNReal.ofReal (C * 4)
  let B := fun (i : Fin s) (x : Cube m) => {y | x = y ∨ (H i).ρ x y ≤ R}
  let f := fun i x => (show (B i x).Nonempty from ⟨x,Or.inl rfl⟩).choose
  have hf : ∀ i x, f i x ∈ B i x := fun i x => (show (B i x).Nonempty from ⟨x,Or.inl rfl⟩).choose_spec
  have hsub : ∀ i x y, (H i).ρ x y ≤ R → B i y ⊆ B i x := by
    intro i x y hxy z hz
    rcases hz with rfl | hz
    · exact Or.inr hxy
    exact Or.inr ((all_ultra (H i) x y z).trans (max_le hxy hz))
  apply cube_contradiction ht hr hp' hs' f
  intro x
  obtain ⟨i,hi⟩ := hram x 4 (by norm_num)
  refine ⟨i,safe_mem.mpr ?_⟩
  intro y hy
  have hxy := hi y (by rw [cube_distance]; exact ENNReal.ofReal_le_ofReal (by exact_mod_cast hy))
  rw [Nat.cast_one,mul_one] at hxy
  have heq : B i x = B i y := Set.Subset.antisymm
    (hsub i y x (by rw [(H i).symm]; exact hxy)) (hsub i x y hxy)
  constructor
  · unfold f
    congr 1
  rcases hf i y with he | he
  · rw [← he]; simp
  have hle := (hdom i y (f i y)).trans he
  rw [cube_distance] at hle
  have hw := ((ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ C * 4)).mp hle).trans (Nat.le_ceil _)
  exact_mod_cast hw
