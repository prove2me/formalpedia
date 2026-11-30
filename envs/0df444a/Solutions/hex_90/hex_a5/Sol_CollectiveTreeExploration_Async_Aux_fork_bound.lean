-- Prove2me | solution 1 for CollectiveTreeExploration.Async.Aux.fork_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:15:30.143493+00:00
-- url     : https://prove2.me/submissions/a767c7f2-b3f8-4dd6-8f78-c8784a49eb96

import Mathlib
import Definitions.hex_40.hex_15.Def_CollectiveTreeExploration_Async_PowerRegularizer
import Definitions.hex_04.hex_49.Def_CollectiveTreeExploration_Async_TreeMining
import Theorems.hex_1c.hex_6e.Thm_CollectiveTreeExploration_Async_lemma_3_1
import Theorems.hex_e5.hex_a4.Thm_CollectiveTreeExploration_Async_lemma_3_8
import Theorems.hex_d1.hex_7b.Thm_CollectiveTreeExploration_Async_Aux_fracMin_deriv
import Theorems.hex_59.hex_47.Thm_CollectiveTreeExploration_Async_Aux_fracMin_static

namespace CollectiveTreeExploration.Async.INT
open scoped BigOperators
open CollectiveTreeExploration.Async
open Classical
variable (T : WTree)
theorem gt_root_mem (hT : T.IsGameTree) : T.root ∈ T.V := by
  obtain ⟨B, hB⟩ := hT.positiveTree
  rw [← hB.1]; exact B.root.property
theorem gt_par_mem (hT : T.IsGameTree) {u : ℕ} (hu : u ∈ T.V) : T.par u ∈ T.V := by
  obtain ⟨B, hB⟩ := hT.positiveTree
  rw [← hB.2.1 ⟨u, hu⟩]; exact (B.parent ⟨u, hu⟩).property
theorem gt_len_pos (hT : T.IsGameTree) {u : ℕ} (hu : u ∈ T.V) (hur : u ≠ T.root) :
    0 < T.len u := by
  obtain ⟨B, hB⟩ := hT.positiveTree
  have h1 : (⟨u, hu⟩ : {v // v ∈ T.V}) ≠ B.root := by
    intro h; apply hur; rw [← hB.1, ← h]
  rw [← hB.2.2 ⟨u, hu⟩ hur]; exact B.W_pos _ h1
theorem gt_len_nonneg (hT : T.IsGameTree) {u : ℕ} (hu : u ∈ T.V) (hur : u ≠ T.root) :
    0 ≤ T.len u := (gt_len_pos T hT hu hur).le
theorem gt_par_root (hT : T.IsGameTree) : T.par T.root = T.root := by
  obtain ⟨B, hB⟩ := hT.positiveTree
  have := hB.2.1 B.root
  rw [B.parent_root, hB.1] at this; exact this.symm
theorem gt_depth (hT : T.IsGameTree) : ∃ dep : ℕ → ℕ, dep T.root = 0 ∧
    ∀ u ∈ T.V, u ≠ T.root → dep (T.par u) + 1 = dep u := by
  obtain ⟨B, hB⟩ := hT.positiveTree
  refine ⟨fun u => if h : u ∈ T.V then B.depth ⟨u, h⟩ else 0, ?_, ?_⟩
  · have hr := gt_root_mem T hT
    simp only [hr, dite_true]
    have : (⟨T.root, hr⟩ : {v // v ∈ T.V}) = B.root := Subtype.ext hB.1.symm
    rw [this, B.depth_root]
  · intro u hu hur
    have hp := gt_par_mem T hT hu
    simp only [hu, hp, dite_true]
    have h1 : (⟨u, hu⟩ : {v // v ∈ T.V}) ≠ B.root := by
      intro h; apply hur; rw [← hB.1, ← h]
    have := B.depth_parent ⟨u, hu⟩ h1
    have h2 : B.parent ⟨u, hu⟩ = ⟨T.par u, hp⟩ := Subtype.ext (hB.2.1 _)
    rw [h2] at this; exact this
theorem par_ne_self (hT : T.IsGameTree) {u : ℕ} (hu : u ∈ T.V) (hur : u ≠ T.root) :
    T.par u ≠ u := by
  obtain ⟨dep, h0, hd⟩ := gt_depth T hT
  intro h; have := hd u hu hur; rw [h] at this; omega
theorem desc_refl (u : ℕ) : T.Desc u u := ⟨0, rfl⟩
theorem desc_par (u : ℕ) : T.Desc u (T.par u) := ⟨1, rfl⟩
theorem desc_trans {a b c : ℕ} (h1 : T.Desc a b) (h2 : T.Desc b c) : T.Desc a c := by
  obtain ⟨n, hn⟩ := h1; obtain ⟨m, hm⟩ := h2
  exact ⟨m + n, by rw [Function.iterate_add_apply, hn, hm]⟩
theorem iterate_mem (hT : T.IsGameTree) {u : ℕ} (hu : u ∈ T.V) (n : ℕ) : T.par^[n] u ∈ T.V := by
  induction n with
  | zero => exact hu
  | succ n ih => rw [Function.iterate_succ_apply']; exact gt_par_mem T hT ih
theorem desc_mem (hT : T.IsGameTree) {u v : ℕ} (hu : u ∈ T.V) (h : T.Desc u v) : v ∈ T.V := by
  obtain ⟨n, rfl⟩ := h; exact iterate_mem T hT hu n
theorem desc_root (hT : T.IsGameTree) {u : ℕ} (hu : u ∈ T.V) : T.Desc u T.root := by
  obtain ⟨dep, h0, hd⟩ := gt_depth T hT
  suffices ∀ n, ∀ u ∈ T.V, dep u = n → T.par^[n] u = T.root from ⟨_, this _ u hu rfl⟩
  intro n
  induction n with
  | zero =>
    intro u hu h
    by_contra hne
    have := hd u hu hne; omega
  | succ n ih =>
    intro u hu h
    have hne : u ≠ T.root := by intro e; rw [e, h0] at h; omega
    have := hd u hu hne
    rw [Function.iterate_succ_apply]
    exact ih _ (gt_par_mem T hT hu) (by omega)
theorem desc_child (hT : T.IsGameTree) {v u : ℕ} (hv : v ∈ T.V) (h : T.Desc v u) (hne : v ≠ u) :
    ∃ w ∈ T.children u, T.Desc v w := by
  classical
  let N := Nat.find h
  have hN : T.par^[N] v = u := Nat.find_spec h
  have hN0 : N ≠ 0 := by intro e; apply hne; rw [← hN, e]; rfl
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hN0
  have hmin : ¬ T.par^[m] v = u := Nat.find_min h (by omega)
  refine ⟨T.par^[m] v, ?_, ⟨m, rfl⟩⟩
  have hw := iterate_mem T hT hv m
  have hp : T.par (T.par^[m] v) = u := by rw [← Function.iterate_succ_apply' T.par m v, ← hm, hN]
  simp only [WTree.children, Finset.mem_filter]
  exact ⟨hw, hmin, hp⟩
theorem leaf_desc_eq (hT : T.IsGameTree) {v ℓ : ℕ} (hv : v ∈ T.V) (hℓ : ℓ ∈ T.leaves)
    (h : T.Desc v ℓ) : v = ℓ := by
  by_contra hne
  obtain ⟨w, hw, -⟩ := desc_child T hT hv h hne
  simp only [WTree.leaves, Finset.mem_filter] at hℓ
  rw [hℓ.2] at hw; simp at hw
theorem leaf_mem {ℓ : ℕ} (hℓ : ℓ ∈ T.leaves) : ℓ ∈ T.V := (Finset.mem_filter.1 hℓ).1
theorem mass_leaf (hT : T.IsGameTree) (y : ℕ → ℝ) {ℓ : ℕ} (hℓ : ℓ ∈ T.leaves) :
    T.mass y ℓ = y ℓ := by
  unfold WTree.mass
  rw [Finset.sum_eq_single ℓ]
  · intro b hb hbl
    simp only [Finset.mem_filter] at hb
    exact absurd (leaf_desc_eq T hT hb.1 hℓ hb.2) hbl
  · intro h; exfalso; apply h
    simp only [Finset.mem_filter]; exact ⟨leaf_mem T hℓ, desc_refl T ℓ⟩
theorem mass_ge (y : ℕ → ℝ) (hy : ∀ v, 0 ≤ y v) {u v : ℕ} (hv : v ∈ T.V) (h : T.Desc v u) :
    y v ≤ T.mass y u := by
  unfold WTree.mass
  exact Finset.single_le_sum (f := y) (fun i _ => hy i) (Finset.mem_filter.2 ⟨hv, h⟩)
theorem mass_nonneg (y : ℕ → ℝ) (hy : ∀ v, 0 ≤ y v) (u : ℕ) : 0 ≤ T.mass y u :=
  Finset.sum_nonneg (fun i _ => hy i)
theorem exists_leaf_below (hT : T.IsGameTree) {u : ℕ} (hu : u ∈ T.V) :
    ∃ ℓ ∈ T.leaves, T.Desc ℓ u := by
  classical
  obtain ⟨dep, h0, hd⟩ := gt_depth T hT
  have hne : (T.V.filter (fun v => T.Desc v u)).Nonempty := ⟨u, Finset.mem_filter.2 ⟨hu, desc_refl T u⟩⟩
  obtain ⟨v, hv, hmax⟩ := Finset.exists_max_image _ dep hne
  simp only [Finset.mem_filter] at hv
  refine ⟨v, ?_, hv.2⟩
  simp only [WTree.leaves, Finset.mem_filter]
  refine ⟨hv.1, ?_⟩
  rw [Finset.eq_empty_iff_forall_notMem]
  intro w hw
  simp only [WTree.children, Finset.mem_filter] at hw
  have hwr : w ≠ T.root := by
    intro e; apply hw.2.1; rw [← hw.2.2, e, gt_par_root T hT]
  have h1 := hd w hw.1 hwr
  have h2 := hmax w (Finset.mem_filter.2 ⟨hw.1, desc_trans T ⟨1, hw.2.2⟩ hv.2⟩)
  rw [hw.2.2] at h1; omega
theorem setLen_isGameTree (hT : T.IsGameTree) (l : ℕ) {L : ℝ} (hL : 0 < L) :
    (T.setLen l L).IsGameTree := by
  obtain ⟨B, hB⟩ := hT.positiveTree
  refine ⟨⟨{ B with W := fun v => if v.val = l then L else B.W v, W_pos := ?_ }, ?_⟩, ?_⟩
  · intro v hv
    split_ifs
    · exact hL
    · exact B.W_pos v hv
  · refine ⟨hB.1, hB.2.1, ?_⟩
    intro v hv
    dsimp only [WTree.setLen]
    by_cases h : v.val = l
    · simp [h]
    · simp only [h, if_false]; rw [Function.update_of_ne h]; exact hB.2.2 v hv
  · exact hT.branching
theorem setLen_setLen (l : ℕ) (L L' : ℝ) : (T.setLen l L).setLen l L' = T.setLen l L' := by
  cases T; simp [WTree.setLen]
theorem setLen_self (l : ℕ) : T.setLen l (T.len l) = T := by
  cases T; simp [WTree.setLen]
theorem setLen_len_self (l : ℕ) (L : ℝ) : (T.setLen l L).len l = L := by
  simp [WTree.setLen]
theorem setLen_len_ne (l : ℕ) (L : ℝ) {u : ℕ} (h : u ≠ l) : (T.setLen l L).len u = T.len u := by
  simp [WTree.setLen, Function.update_of_ne h]
theorem elongAt_eq (l : ℕ) (s : ℝ) : T.elongAt l s = T.setLen l (T.len l + s) := rfl
end CollectiveTreeExploration.Async.INT


namespace CollectiveTreeExploration.Async.INT
open scoped BigOperators
open CollectiveTreeExploration.Async
open Classical
section
variable (k : ℕ) (T : WTree) (l : ℕ)
noncomputable def Y (L : ℝ) : ℕ → ℝ := (T.setLen l L).fracMin k
noncomputable def Dy (L : ℝ) : ℕ → ℝ := (T.setLen l L).ydot k l
noncomputable def sgn (u : ℕ) : ℝ := if u ∈ T.pathVerts l T.root then -1 else 1
noncomputable def Phf (L : ℝ) : ℝ := (T.setLen l L).Phi k (Y k T l L)
theorem sgn_sq (u : ℕ) : sgn T l u * sgn T l u = 1 := by
  unfold sgn; split_ifs <;> norm_num
end
section
variable (k : ℕ) (hk : 2 ≤ k) (T : WTree) (hT : T.IsGameTree) (l : ℕ) (hl : l ∈ T.leaves)
  (hlr : l ≠ T.root)
include hk hT hl hlr
theorem hasDerivAt_Y {L : ℝ} (hL : 0 < L) (v : ℕ) :
    HasDerivAt (fun L' => Y k T l L' v) (Dy k T l L v) L := by
  have h := (lemma_3_1 k hk (T.setLen l L) (setLen_isGameTree T hT l hL)).2.2 l hl hlr
  have h1 := h.1 v
  simp only [setLen_setLen, setLen_len_self] at h1
  exact h1
theorem hasDerivAt_mass {L : ℝ} (hL : 0 < L) (u : ℕ) :
    HasDerivAt (fun L' => T.mass (Y k T l L') u) (T.mass (Dy k T l L) u) L := by
  unfold WTree.mass
  exact HasDerivAt.fun_sum (fun v _ => hasDerivAt_Y k hk T hT l hl hlr hL v)
theorem sgn_deriv_nonneg {L : ℝ} (hL : 0 < L) {u : ℕ} (hu : u ∈ T.V) :
    0 ≤ sgn T l u * T.mass (Dy k T l L) u := by
  have h := (lemma_3_1 k hk (T.setLen l L) (setLen_isGameTree T hT l hL)).2.2 l hl hlr
  unfold sgn
  split_ifs with hp
  · have : T.mass (Dy k T l L) u ≤ 0 := h.2.1 u hp
    linarith
  · have : 0 ≤ T.mass (Dy k T l L) u := h.2.2 u hu hp
    linarith
theorem hasDerivAt_Phf {L : ℝ} (hL : 0 < L) :
    HasDerivAt (fun L' => Phf k T l L') (Y k T l L l ^ pexp k) L := by
  have h := (Aux.fracMin_deriv k hk (T.setLen l L) (setLen_isGameTree T hT l hL) l hl hlr).2.1
  simp only [setLen_setLen, setLen_len_self] at h
  exact h
theorem continuousOn_Y (v : ℕ) : ContinuousOn (fun L => Y k T l L v) (Set.Ioi 0) := by
  intro L hL
  exact (hasDerivAt_Y k hk T hT l hl hlr hL v).continuousAt.continuousWithinAt
theorem continuousOn_mass (u : ℕ) : ContinuousOn (fun L => T.mass (Y k T l L) u) (Set.Ioi 0) := by
  intro L hL
  exact (hasDerivAt_mass k hk T hT l hl hlr hL u).continuousAt.continuousWithinAt
theorem monotoneOn_sgn_mass {u : ℕ} (hu : u ∈ T.V) :
    MonotoneOn (fun L => sgn T l u * T.mass (Y k T l L) u) (Set.Ioi 0) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ioi 0)
  · exact (continuousOn_mass k hk T hT l hl hlr u).const_smul (sgn T l u)
  · intro L hL; rw [interior_Ioi] at hL
    exact ((hasDerivAt_mass k hk T hT l hl hlr hL u).const_mul (sgn T l u)).differentiableAt.differentiableWithinAt
  · intro L hL; rw [interior_Ioi] at hL
    rw [((hasDerivAt_mass k hk T hT l hl hlr hL u).const_mul (sgn T l u)).deriv]
    exact sgn_deriv_nonneg k hk T hT l hl hlr hL hu
theorem monotoneOn_Phf : MonotoneOn (fun L => Phf k T l L) (Set.Ioi 0) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ioi 0)
  · intro L hL; exact (hasDerivAt_Phf k hk T hT l hl hlr hL).continuousAt.continuousWithinAt
  · intro L hL; rw [interior_Ioi] at hL
    exact (hasDerivAt_Phf k hk T hT l hl hlr hL).differentiableAt.differentiableWithinAt
  · intro L hL; rw [interior_Ioi] at hL
    rw [(hasDerivAt_Phf k hk T hT l hl hlr hL).deriv]
    have hpos := (Aux.fracMin_static k hk (T.setLen l L) (setLen_isGameTree T hT l hL)).2.2.1 l hl
    exact Real.rpow_nonneg hpos.le _
end
theorem eps_pos {k : ℕ} (hk : 2 ≤ k) : 0 < eps k := by
  unfold eps
  have h1 : (4 : ℝ) ≤ 2 * k := by have : (2:ℝ) ≤ k := by exact_mod_cast hk
                                  linarith
  apply div_pos (Real.log_pos (by norm_num)) (Real.log_pos (by linarith))
theorem eps_le_one {k : ℕ} (hk : 2 ≤ k) : eps k ≤ 1 := by
  unfold eps
  have h1 : (4 : ℝ) ≤ 2 * k := by have : (2:ℝ) ≤ k := by exact_mod_cast hk
                                  linarith
  rw [div_le_one (Real.log_pos (by linarith))]
  exact Real.log_le_log (by norm_num) (by linarith)
theorem half_le_rpow_eps {k : ℕ} (hk : 2 ≤ k) {x : ℝ} (hx : 1 / 2 ≤ x) : 1 / 2 ≤ x ^ eps k := by
  have he := eps_pos hk
  have h1 : (1 / 2 : ℝ) ^ eps k ≤ x ^ eps k := Real.rpow_le_rpow (by norm_num) hx he.le
  have h2 : (1 / 2 : ℝ) ^ (1 : ℝ) ≤ (1 / 2 : ℝ) ^ eps k :=
    Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (eps_le_one hk)
  rw [Real.rpow_one] at h2; linarith
theorem rpow_pexp {k : ℕ} {x : ℝ} (hx : 0 < x) : x ^ pexp k = x * x ^ eps k := by
  unfold pexp; rw [Real.rpow_add hx, Real.rpow_one]
theorem log2k_pos {k : ℕ} (hk : 2 ≤ k) : 0 < Real.log (2 * (k : ℝ)) := by
  have : (2:ℝ) ≤ k := by exact_mod_cast hk
  exact Real.log_pos (by linarith)
noncomputable def Kp (k : ℕ) : ℝ := 2 + 4 * Real.log (2 * (k : ℝ)) / eps k
theorem Kp_pos {k : ℕ} (hk : 2 ≤ k) : 0 < Kp k := by
  unfold Kp; have := log2k_pos hk; have := eps_pos hk; positivity
theorem pointwise_arith {k : ℕ} (hk : 2 ≤ k) {Yl S R : ℝ} (hY : 1 / 2 ≤ Yl)
    (hS : S ≤ 2 * R) (hR : R ≤ 2 * Yl ^ pexp k / eps k * Real.log (k / Yl)) :
    S + Yl ≤ Kp k * Yl ^ pexp k := by
  have he := eps_pos hk
  have hYpos : 0 < Yl := by linarith
  have hp := rpow_pexp (k := k) hYpos
  have hh := half_le_rpow_eps hk hY
  have hYp : Yl ≤ 2 * Yl ^ pexp k := by rw [hp]; nlinarith
  have hkpos : (0:ℝ) < k := by have : (2:ℝ) ≤ k := by exact_mod_cast hk
                               linarith
  have hlog : Real.log (k / Yl) ≤ Real.log (2 * k) := by
    apply Real.log_le_log (div_pos hkpos hYpos)
    rw [div_le_iff₀ hYpos]; nlinarith
  have hYp0 : 0 ≤ Yl ^ pexp k := Real.rpow_nonneg hYpos.le _
  have h3 : 2 * Yl ^ pexp k / eps k * Real.log (k / Yl) ≤
      2 * Yl ^ pexp k / eps k * Real.log (2 * k) :=
    mul_le_mul_of_nonneg_left hlog (by positivity)
  unfold Kp
  have : 2 * (2 * Yl ^ pexp k / eps k * Real.log (2 * k)) = 4 * Real.log (2 * k) / eps k * Yl ^ pexp k := by
    field_simp; ring
  nlinarith
section
variable (k : ℕ) (T : WTree) (l : ℕ)
noncomputable def Yc (t : ℝ) : ℝ := Y k T l (max t (T.len l)) l
noncomputable def Qf (L : ℝ) : ℝ :=
  ∑ u ∈ T.V.erase T.root, sgn T l u * (T.setLen l L).len u * T.mass (Y k T l L) u +
    ∫ t in T.len l..L, Yc k T l t
theorem OT_setLen (a : ℝ) (y y' : ℕ → ℝ) :
    (T.setLen l a).OT y y' = ∑ u ∈ T.V.erase T.root, (T.setLen l a).len u * |T.mass y u - T.mass y' u| :=
  rfl
theorem hasDerivAt_len (u : ℕ) (L : ℝ) :
    HasDerivAt (fun L => (T.setLen l L).len u) (if u = l then 1 else 0) L := by
  by_cases h : u = l
  · subst h
    have : (fun L => (T.setLen u L).len u) = fun L => L := funext (fun L => setLen_len_self T u L)
    rw [this]; simp only [if_true]; exact hasDerivAt_id L
  · have : (fun L => (T.setLen l L).len u) = fun _ => T.len u := funext (fun L => setLen_len_ne T l L h)
    rw [this]; simp only [h, if_false]; exact hasDerivAt_const L _
end
section
variable (k : ℕ) (hk : 2 ≤ k) (T : WTree) (hT : T.IsGameTree) (l : ℕ) (hl : l ∈ T.leaves)
  (hlr : l ≠ T.root)
include hk hT hl hlr
theorem Y_nonneg {L : ℝ} (hL : 0 < L) (v : ℕ) : 0 ≤ Y k T l L v :=
  (Aux.fracMin_static k hk (T.setLen l L) (setLen_isGameTree T hT l hL)).1.1.2.1 v
theorem l_mem_path : l ∈ T.pathVerts l T.root := by
  simp only [WTree.pathVerts, Finset.mem_filter]
  exact ⟨leaf_mem T hl, desc_refl T l, desc_root T hT (leaf_mem T hl), hlr⟩
theorem sgn_l : sgn T l l = -1 := by
  unfold sgn; rw [if_pos (l_mem_path k hk T hT l hl hlr)]
theorem Y_len : Y k T l (T.len l) = T.fracMin k := by
  unfold Y; rw [setLen_self]
theorem len_pos_l : 0 < T.len l := gt_len_pos T hT (leaf_mem T hl) hlr
theorem abs_eq_sgn {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) {u : ℕ} (hu : u ∈ T.V) :
    |T.mass (Y k T l a) u - T.mass (Y k T l b) u| =
      sgn T l u * (T.mass (Y k T l b) u - T.mass (Y k T l a) u) := by
  have h := monotoneOn_sgn_mass k hk T hT l hl hlr hu ha (lt_of_lt_of_le ha hab) hab
  simp only at h
  unfold sgn at h ⊢
  split_ifs at h ⊢
  · rw [abs_of_nonneg (by linarith)]; ring
  · rw [abs_of_nonpos (by linarith)]; ring
theorem continuous_Yc : Continuous (Yc k T l) := by
  have h := continuousOn_Y k hk T hT l hl hlr l
  have hc : Continuous (fun t : ℝ => max t (T.len l)) := continuous_id.max continuous_const
  exact h.comp_continuous hc (fun t => lt_of_lt_of_le (len_pos_l k hk T hT l hl hlr) (le_max_right _ _))
theorem Yc_eq {t : ℝ} (ht : T.len l ≤ t) : Yc k T l t = Y k T l t l := by
  unfold Yc; rw [max_eq_left ht]
theorem OT_le_Q {a b : ℝ} (ha : T.len l ≤ a) (hab : a ≤ b) :
    (T.setLen l a).OT (Y k T l a) (Y k T l b) ≤ Qf k T l b - Qf k T l a := by
  have hL0 := len_pos_l k hk T hT l hl hlr
  have ha0 : 0 < a := lt_of_lt_of_le hL0 ha
  rw [OT_setLen]
  have hcont := continuous_Yc k hk T hT l hl hlr
  have hint : ∀ x y : ℝ, IntervalIntegrable (Yc k T l) MeasureTheory.volume x y :=
    fun x y => hcont.intervalIntegrable x y
  have hQ : Qf k T l b - Qf k T l a =
      (∑ u ∈ T.V.erase T.root, sgn T l u * (T.setLen l b).len u * T.mass (Y k T l b) u -
        ∑ u ∈ T.V.erase T.root, sgn T l u * (T.setLen l a).len u * T.mass (Y k T l a) u) +
      ∫ t in a..b, Yc k T l t := by
    unfold Qf
    have := intervalIntegral.integral_add_adjacent_intervals (hint (T.len l) a) (hint a b)
    linarith
  rw [hQ]
  have h1 : ∑ u ∈ T.V.erase T.root, (T.setLen l a).len u *
      |T.mass (Y k T l a) u - T.mass (Y k T l b) u| =
      ∑ u ∈ T.V.erase T.root, (T.setLen l a).len u *
      (sgn T l u * (T.mass (Y k T l b) u - T.mass (Y k T l a) u)) := by
    apply Finset.sum_congr rfl
    intro u hu
    rw [abs_eq_sgn k hk T hT l hl hlr ha0 hab (Finset.mem_of_mem_erase hu)]
  rw [h1]
  have h2 : (∑ u ∈ T.V.erase T.root, sgn T l u * (T.setLen l b).len u * T.mass (Y k T l b) u -
        ∑ u ∈ T.V.erase T.root, sgn T l u * (T.setLen l a).len u * T.mass (Y k T l a) u) -
      ∑ u ∈ T.V.erase T.root, (T.setLen l a).len u *
        (sgn T l u * (T.mass (Y k T l b) u - T.mass (Y k T l a) u)) =
      ∑ u ∈ T.V.erase T.root, sgn T l u * ((T.setLen l b).len u - (T.setLen l a).len u) *
        T.mass (Y k T l b) u := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro u _; ring
  have hlmem : l ∈ T.V.erase T.root := Finset.mem_erase.2 ⟨hlr, leaf_mem T hl⟩
  have h3 : ∑ u ∈ T.V.erase T.root, sgn T l u * ((T.setLen l b).len u - (T.setLen l a).len u) *
        T.mass (Y k T l b) u = -((b - a) * Y k T l b l) := by
    rw [Finset.sum_eq_single l]
    · rw [sgn_l k hk T hT l hl hlr, setLen_len_self, setLen_len_self, mass_leaf T hT _ hl]; ring
    · intro u _ hul
      rw [setLen_len_ne T l b hul, setLen_len_ne T l a hul]; ring
    · intro h; exact absurd hlmem h
  have h4 : (b - a) * Y k T l b l ≤ ∫ t in a..b, Yc k T l t := by
    have hc : ∫ t in a..b, Y k T l b l = (b - a) * Y k T l b l := by simp
    rw [← hc]
    apply intervalIntegral.integral_mono_on hab intervalIntegrable_const (hint a b)
    intro t ht
    rw [Yc_eq k hk T hT l hl hlr (le_trans ha ht.1)]
    have hm := monotoneOn_sgn_mass k hk T hT l hl hlr (leaf_mem T hl) (lt_of_lt_of_le ha0 ht.1)
      (lt_of_lt_of_le ha0 hab) ht.2
    simp only [sgn_l k hk T hT l hl hlr, mass_leaf T hT _ hl] at hm
    linarith
  linarith
end
theorem fin_telescope : ∀ (n : ℕ) (g : Fin (n + 1) → ℝ),
    ∑ i : Fin n, (g i.succ - g i.castSucc) = g (Fin.last n) - g 0
  | 0, g => by simp
  | n + 1, g => by
    rw [Fin.sum_univ_castSucc]
    have := fin_telescope n (fun i => g i.castSucc)
    simp only [Fin.succ_castSucc, Fin.castSucc_zero] at this ⊢
    rw [this, Fin.succ_last]
    ring
section
variable (k : ℕ) (T : WTree) (l : ℕ)
noncomputable def Sf (L : ℝ) : ℝ :=
  ∑ u ∈ T.V.erase T.root, sgn T l u * (T.setLen l L).len u * T.mass (Dy k T l L) u
noncomputable def Psi (L : ℝ) : ℝ :=
  Qf k T l L + (∫ t in T.len l..L, Yc k T l t) - Kp k * Phf k T l L
theorem abs_sgn (u : ℕ) : |sgn T l u| = 1 := by
  unfold sgn; split_ifs <;> norm_num
end
section
variable (k : ℕ) (hk : 2 ≤ k) (T : WTree) (hT : T.IsGameTree) (l : ℕ) (hl : l ∈ T.leaves)
  (hlr : l ≠ T.root)
include hk hT hl hlr
theorem leaf_ge_half (hy0 : ∀ ℓ ∈ T.leaves, (1 / 2 : ℝ) ≤ T.fracMin k ℓ) {L : ℝ}
    (hL : T.len l ≤ L) (hYl : 1 / 2 ≤ Y k T l L l) {ℓ : ℕ} (hℓ : ℓ ∈ T.leaves) :
    1 / 2 ≤ Y k T l L ℓ := by
  by_cases h : ℓ = l
  · subst h; exact hYl
  · have hL0 := len_pos_l k hk T hT l hl hlr
    have hsg : sgn T l ℓ = 1 := by
      unfold sgn; rw [if_neg]; intro hp
      simp only [WTree.pathVerts, Finset.mem_filter] at hp
      exact h (leaf_desc_eq T hT (leaf_mem T hl) hℓ hp.2.1).symm
    have hm := monotoneOn_sgn_mass k hk T hT l hl hlr (leaf_mem T hℓ)
      (show T.len l ∈ Set.Ioi (0:ℝ) from hL0) (show L ∈ Set.Ioi (0:ℝ) from lt_of_lt_of_le hL0 hL) hL
    simp only [hsg, one_mul, mass_leaf T hT _ hℓ] at hm
    rw [Y_len k hk T hT l hl hlr] at hm
    linarith [hy0 ℓ hℓ]
theorem mass_ge_half (hy0 : ∀ ℓ ∈ T.leaves, (1 / 2 : ℝ) ≤ T.fracMin k ℓ) {L : ℝ}
    (hL : T.len l ≤ L) (hYl : 1 / 2 ≤ Y k T l L l) {u : ℕ} (hu : u ∈ T.V) :
    1 / 2 ≤ T.mass (Y k T l L) u := by
  obtain ⟨ℓ, hℓ, hd⟩ := exists_leaf_below T hT hu
  have hL' : 0 < L := lt_of_lt_of_le (len_pos_l k hk T hT l hl hlr) hL
  have := mass_ge T (Y k T l L) (fun v => Y_nonneg k hk T hT l hl hlr hL' v) (leaf_mem T hℓ) hd
  linarith [leaf_ge_half k hk T hT l hl hlr hy0 hL hYl hℓ]
theorem Sf_le (hy0 : ∀ ℓ ∈ T.leaves, (1 / 2 : ℝ) ≤ T.fracMin k ℓ) {L : ℝ}
    (hL : T.len l ≤ L) (hYl : 1 / 2 ≤ Y k T l L l) :
    Sf k T l L ≤ 2 * (T.setLen l L).rhoNormYdot k l := by
  have hL' : 0 < L := lt_of_lt_of_le (len_pos_l k hk T hT l hl hlr) hL
  have hT' := setLen_isGameTree T hT l hL'
  have key : ∀ u ∈ T.V.erase T.root, sgn T l u * (T.setLen l L).len u * T.mass (Dy k T l L) u ≤
      2 * ((T.setLen l L).len u * (T.mass (Y k T l L) u) ^ eps k * |T.mass (Dy k T l L) u|) := by
    intro u hu
    have huV := Finset.mem_of_mem_erase hu
    have hur := Finset.ne_of_mem_erase hu
    have h0 := sgn_deriv_nonneg k hk T hT l hl hlr hL' huV
    have habs : |T.mass (Dy k T l L) u| = sgn T l u * T.mass (Dy k T l L) u := by
      rw [← abs_of_nonneg h0, abs_mul, abs_sgn, one_mul]
    have hlen : 0 ≤ (T.setLen l L).len u := gt_len_nonneg (T.setLen l L) hT' huV hur
    have hM := half_le_rpow_eps hk (mass_ge_half k hk T hT l hl hlr hy0 hL hYl huV)
    rw [habs]
    have : 0 ≤ (T.setLen l L).len u * (sgn T l u * T.mass (Dy k T l L) u) := mul_nonneg hlen h0
    nlinarith
  calc Sf k T l L ≤ ∑ u ∈ T.V.erase T.root,
        2 * ((T.setLen l L).len u * (T.mass (Y k T l L) u) ^ eps k * |T.mass (Dy k T l L) u|) :=
        Finset.sum_le_sum key
    _ = 2 * (T.setLen l L).rhoNormYdot k l := by rw [← Finset.mul_sum]; rfl
theorem hasDerivAt_Psi {L : ℝ} (hL : 0 < L) :
    HasDerivAt (Psi k T l) ((-(Y k T l L l) + Sf k T l L + Yc k T l L) + Yc k T l L -
      Kp k * Y k T l L l ^ pexp k) L := by
  have hcont := continuous_Yc k hk T hT l hl hlr
  have hsum : HasDerivAt (fun L => ∑ u ∈ T.V.erase T.root,
      sgn T l u * (T.setLen l L).len u * T.mass (Y k T l L) u)
      (∑ u ∈ T.V.erase T.root, (sgn T l u * (if u = l then 1 else 0) * T.mass (Y k T l L) u +
        sgn T l u * (T.setLen l L).len u * T.mass (Dy k T l L) u)) L := by
    apply HasDerivAt.fun_sum
    intro u _
    exact ((hasDerivAt_len T l u L).const_mul (sgn T l u)).mul (hasDerivAt_mass k hk T hT l hl hlr hL u)
  have hlmem : l ∈ T.V.erase T.root := Finset.mem_erase.2 ⟨hlr, leaf_mem T hl⟩
  have hval : (∑ u ∈ T.V.erase T.root, (sgn T l u * (if u = l then 1 else 0) * T.mass (Y k T l L) u +
        sgn T l u * (T.setLen l L).len u * T.mass (Dy k T l L) u)) = -(Y k T l L l) + Sf k T l L := by
    rw [Finset.sum_add_distrib]
    unfold Sf
    congr 1
    rw [Finset.sum_eq_single l]
    · rw [sgn_l k hk T hT l hl hlr, mass_leaf T hT _ hl]; simp
    · intro u _ hul; simp [hul]
    · intro h; exact absurd hlmem h
  rw [hval] at hsum
  have hI := (hcont.integral_hasStrictDerivAt (T.len l) L).hasDerivAt
  have hQ : HasDerivAt (Qf k T l) (-(Y k T l L l) + Sf k T l L + Yc k T l L) L := hsum.add hI
  exact (hQ.add hI).sub ((hasDerivAt_Phf k hk T hT l hl hlr hL).const_mul (Kp k))
theorem antitoneOn_Psi (hy0 : ∀ ℓ ∈ T.leaves, (1 / 2 : ℝ) ≤ T.fracMin k ℓ) (τ : ℝ)
    (hyl : ∀ s ∈ Set.Ico 0 τ, (1 / 2 : ℝ) ≤ (T.elongAt l s).fracMin k l) :
    AntitoneOn (Psi k T l) (Set.Icc (T.len l) (T.len l + τ)) := by
  have hL0 := len_pos_l k hk T hT l hl hlr
  apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
  · intro L hL
    exact (hasDerivAt_Psi k hk T hT l hl hlr (lt_of_lt_of_le hL0 hL.1)).continuousAt.continuousWithinAt
  · intro L hL; rw [interior_Icc] at hL
    exact (hasDerivAt_Psi k hk T hT l hl hlr (lt_trans hL0 hL.1)).differentiableAt.differentiableWithinAt
  · intro L hL; rw [interior_Icc] at hL
    rw [(hasDerivAt_Psi k hk T hT l hl hlr (lt_trans hL0 hL.1)).deriv]
    have hle : T.len l ≤ L := hL.1.le
    rw [Yc_eq k hk T hT l hl hlr hle]
    have hYl : 1 / 2 ≤ Y k T l L l := by
      have := hyl (L - T.len l) ⟨by linarith [hL.1], by linarith [hL.2]⟩
      rw [elongAt_eq, show T.len l + (L - T.len l) = L by ring] at this
      exact this
    have hS := Sf_le k hk T hT l hl hlr hy0 hle hYl
    have hL' : 0 < L := lt_trans hL0 hL.1
    have hR := lemma_3_8 k hk (T.setLen l L) (setLen_isGameTree T hT l hL') l hl hlr
    have := pointwise_arith hk (Yl := Y k T l L l) hYl hS hR
    linarith
theorem elong_main (hy0 : ∀ ℓ ∈ T.leaves, (1 / 2 : ℝ) ≤ T.fracMin k ℓ) {τ : ℝ} (hτ : 0 ≤ τ)
    (hyl : ∀ s ∈ Set.Ico 0 τ, (1 / 2 : ℝ) ≤ (T.elongAt l s).fracMin k l) :
    (∫ t in T.len l..T.len l + τ, Yc k T l t) + (Qf k T l (T.len l + τ) - Qf k T l (T.len l)) ≤
      Kp k * (Phf k T l (T.len l + τ) - Phf k T l (T.len l)) := by
  have h := antitoneOn_Psi k hk T hT l hl hlr hy0 τ hyl
    (show T.len l ∈ Set.Icc (T.len l) (T.len l + τ) from ⟨le_refl _, by linarith⟩)
    (show T.len l + τ ∈ Set.Icc (T.len l) (T.len l + τ) from ⟨by linarith, le_refl _⟩) (by linarith)
  unfold Psi at h
  simp only [intervalIntegral.integral_same] at h
  linarith
end
theorem Kp_le {k : ℕ} (hk : 2 ≤ k) : Kp k ≤ 32 * Real.log (2 * (k : ℝ)) / eps k := by
  have he := eps_pos hk
  have he1 := eps_le_one hk
  have hkr : (2:ℝ) ≤ k := by exact_mod_cast hk
  have h1 : Real.log 2 ≤ Real.log (2 * (k : ℝ)) := Real.log_le_log (by norm_num) (by linarith)
  have h2 := Real.log_two_gt_d9
  have h3 : Real.log (2 * (k : ℝ)) ≤ Real.log (2 * (k : ℝ)) / eps k := by
    rw [le_div_iff₀ he]; nlinarith
  unfold Kp
  have : 32 * Real.log (2 * (k : ℝ)) / eps k = 32 * (Real.log (2 * (k : ℝ)) / eps k) := by ring
  have : 4 * Real.log (2 * (k : ℝ)) / eps k = 4 * (Real.log (2 * (k : ℝ)) / eps k) := by ring
  nlinarith
section
variable (k : ℕ) (hk : 2 ≤ k) (T : WTree) (hT : T.IsGameTree) (l : ℕ) (hl : l ∈ T.leaves)
  (hlr : l ≠ T.root)
include hk hT hl hlr
theorem OT_nonneg' {a : ℝ} (ha : 0 < a) (y y' : ℕ → ℝ) : 0 ≤ (T.setLen l a).OT y y' := by
  rw [OT_setLen]
  apply Finset.sum_nonneg
  intro u hu
  exact mul_nonneg (gt_len_nonneg (T.setLen l a) (setLen_isGameTree T hT l ha)
    (Finset.mem_of_mem_erase hu) (Finset.ne_of_mem_erase hu)) (abs_nonneg _)
theorem Yc_nonneg (t : ℝ) : 0 ≤ Yc k T l t :=
  Y_nonneg k hk T hT l hl hlr (lt_of_lt_of_le (len_pos_l k hk T hT l hl hlr) (le_max_right _ _)) l
theorem Phf_len : Phf k T l (T.len l) = T.Phi k (T.fracMin k) := by
  unfold Phf Y; rw [setLen_self]
theorem service_eq {τ : ℝ} (hτ : 0 ≤ τ) :
    (∫⁻ s in Set.Icc 0 τ, ENNReal.ofReal ((T.elongAt l s).fracMin k l)) =
      ENNReal.ofReal (∫ t in T.len l..T.len l + τ, Yc k T l t) := by
  have hc := continuous_Yc k hk T hT l hl hlr
  have hc' : Continuous (fun s => Yc k T l (T.len l + s)) := hc.comp (continuous_const.add continuous_id)
  rw [MeasureTheory.setLIntegral_congr_fun measurableSet_Icc
    (g := fun s => ENNReal.ofReal (Yc k T l (T.len l + s)))]
  · rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal (hc'.continuousOn.integrableOn_Icc)
      (Filter.Eventually.of_forall (fun s => Yc_nonneg k hk T hT l hl hlr _))]
    congr 1
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hτ,
      intervalIntegral.integral_comp_add_left (fun t => Yc k T l t), add_zero]
  · intro s hs
    simp only
    rw [Yc_eq k hk T hT l hl hlr (by linarith [hs.1])]
    rfl
theorem variation_le {τ : ℝ} (hτ : 0 ≤ τ) :
    T.variation l τ (fun s => (T.elongAt l s).fracMin k) ≤
      ENNReal.ofReal (Qf k T l (T.len l + τ) - Qf k T l (T.len l)) := by
  have hL0 := len_pos_l k hk T hT l hl hlr
  unfold WTree.variation
  apply iSup_le; intro n; apply iSup_le; intro s; apply iSup_le; intro ⟨hmono, h0, hlast⟩
  have hs0 : ∀ i, 0 ≤ s i := fun i => by rw [← h0]; exact hmono (Fin.zero_le _)
  have hstep : ∀ i : Fin n, (T.elongAt l (s i.castSucc)).OT ((T.elongAt l (s i.castSucc)).fracMin k)
      ((T.elongAt l (s i.succ)).fracMin k) ≤
      Qf k T l (T.len l + s i.succ) - Qf k T l (T.len l + s i.castSucc) := by
    intro i
    have := OT_le_Q k hk T hT l hl hlr (a := T.len l + s i.castSucc) (b := T.len l + s i.succ)
      (by linarith [hs0 i.castSucc]) (by linarith [hmono (Fin.castSucc_lt_succ (i := i)).le])
    exact this
  calc ∑ i : Fin n, ENNReal.ofReal ((T.elongAt l (s i.castSucc)).OT
        ((T.elongAt l (s i.castSucc)).fracMin k) ((T.elongAt l (s i.succ)).fracMin k))
      ≤ ∑ i : Fin n, ENNReal.ofReal (Qf k T l (T.len l + s i.succ) - Qf k T l (T.len l + s i.castSucc)) :=
        Finset.sum_le_sum (fun i _ => ENNReal.ofReal_le_ofReal (hstep i))
    _ = ENNReal.ofReal (∑ i : Fin n, (Qf k T l (T.len l + s i.succ) - Qf k T l (T.len l + s i.castSucc))) := by
        rw [ENNReal.ofReal_sum_of_nonneg]
        intro i _
        exact le_trans (OT_nonneg' k hk T hT l hl hlr (a := T.len l + s i.castSucc)
          (by linarith [hs0 i.castSucc])
          ((T.elongAt l (s i.castSucc)).fracMin k) ((T.elongAt l (s i.succ)).fracMin k)) (hstep i)
    _ = ENNReal.ofReal (Qf k T l (T.len l + τ) - Qf k T l (T.len l)) := by
        rw [fin_telescope n (fun i => Qf k T l (T.len l + s i)), hlast, h0, add_zero]
theorem elong_cost_le (hy0 : ∀ ℓ ∈ T.leaves, (1 / 2 : ℝ) ≤ T.fracMin k ℓ) {τ : ℝ} (hτ : 0 ≤ τ)
    (hyl : ∀ s ∈ Set.Ico 0 τ, (1 / 2 : ℝ) ≤ (T.elongAt l s).fracMin k l) :
    T.elongCost l τ (fun s => (T.elongAt l s).fracMin k) ≤
      ENNReal.ofReal (Kp k * ((T.elongAt l τ).Phi k ((T.elongAt l τ).fracMin k) - T.Phi k (T.fracMin k))) := by
  have hL0 := len_pos_l k hk T hT l hl hlr
  have hm := elong_main k hk T hT l hl hlr hy0 hτ hyl
  have hI : 0 ≤ ∫ t in T.len l..T.len l + τ, Yc k T l t :=
    intervalIntegral.integral_nonneg (by linarith) (fun t _ => Yc_nonneg k hk T hT l hl hlr t)
  have hQ : 0 ≤ Qf k T l (T.len l + τ) - Qf k T l (T.len l) := by
    have h1 := OT_le_Q k hk T hT l hl hlr (a := T.len l) (b := T.len l + τ) le_rfl (by linarith)
    have h2 := OT_nonneg' k hk T hT l hl hlr hL0 (Y k T l (T.len l)) (Y k T l (T.len l + τ))
    linarith
  unfold WTree.elongCost
  rw [service_eq k hk T hT l hl hlr hτ]
  calc _ ≤ ENNReal.ofReal (∫ t in T.len l..T.len l + τ, Yc k T l t) +
        ENNReal.ofReal (Qf k T l (T.len l + τ) - Qf k T l (T.len l)) :=
        add_le_add le_rfl (variation_le k hk T hT l hl hlr hτ)
    _ = ENNReal.ofReal ((∫ t in T.len l..T.len l + τ, Yc k T l t) +
        (Qf k T l (T.len l + τ) - Qf k T l (T.len l))) := (ENNReal.ofReal_add hI hQ).symm
    _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        rw [← Phf_len k hk T hT l hl hlr]
        exact hm
end
end CollectiveTreeExploration.Async.INT


namespace CollectiveTreeExploration.Async.INT
open scoped BigOperators
open CollectiveTreeExploration.Async
open Classical
section
variable (T : WTree)
theorem lt_fresh {v : ℕ} (hv : v ∈ T.V) : v < T.fresh := by
  unfold WTree.fresh
  have := Finset.le_sup (f := id) hv
  simp only [id] at this
  omega
theorem mem_forkLabels (m v : ℕ) : v ∈ T.forkLabels m ↔ T.fresh ≤ v ∧ v < T.fresh + m := by
  unfold WTree.forkLabels
  simp only [Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩; omega
  · intro h; exact ⟨v - T.fresh, by omega, by omega⟩
theorem card_forkLabels (m : ℕ) : (T.forkLabels m).card = m := by
  unfold WTree.forkLabels
  rw [Finset.card_image_of_injective _ (fun a b h => by simpa using h), Finset.card_range]
theorem not_new {v : ℕ} (hv : v ∈ T.V) (m : ℕ) : ¬ (T.fresh ≤ v ∧ v < T.fresh + m) := by
  have := lt_fresh T hv; omega
theorem not_mem_forkLabels {v : ℕ} (hv : v ∈ T.V) (m : ℕ) : v ∉ T.forkLabels m := by
  rw [mem_forkLabels]; exact not_new T hv m
theorem disj_forkLabels (m : ℕ) : Disjoint T.V (T.forkLabels m) := by
  rw [Finset.disjoint_left]; intro v hv h
  exact not_mem_forkLabels T hv m h
end
section
variable (T : WTree) (l m : ℕ)
noncomputable def merge (w : ℕ → ℝ) (v : ℕ) : ℝ :=
  if v ∈ T.V then w v + (if v = l then ∑ j ∈ T.forkLabels m, w j else 0) else 0
variable (s : ℝ)
theorem fork_V : (T.fork l m s).V = T.V ∪ T.forkLabels m := rfl
theorem fork_root : (T.fork l m s).root = T.root := rfl
theorem fork_par_old {v : ℕ} (hv : v ∈ T.V) : (T.fork l m s).par v = T.par v := by
  show (if T.fresh ≤ v ∧ v < T.fresh + m then l else T.par v) = T.par v
  rw [if_neg (not_new T hv m)]
theorem fork_len_old {v : ℕ} (hv : v ∈ T.V) : (T.fork l m s).len v = T.len v := by
  show (if T.fresh ≤ v ∧ v < T.fresh + m then s else T.len v) = T.len v
  rw [if_neg (not_new T hv m)]
theorem fork_par_new {j : ℕ} (hj : j ∈ T.forkLabels m) : (T.fork l m s).par j = l := by
  show (if T.fresh ≤ j ∧ j < T.fresh + m then l else T.par j) = l
  rw [if_pos ((mem_forkLabels T m j).1 hj)]
theorem fork_len_new {j : ℕ} (hj : j ∈ T.forkLabels m) : (T.fork l m s).len j = s := by
  show (if T.fresh ≤ j ∧ j < T.fresh + m then s else T.len j) = s
  rw [if_pos ((mem_forkLabels T m j).1 hj)]
variable (hT : T.IsGameTree) (hlV : l ∈ T.V)
include hT
theorem fork_iterate_old {v : ℕ} (hv : v ∈ T.V) (n : ℕ) :
    (T.fork l m s).par^[n] v = T.par^[n] v := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
      fork_par_old T l m s (iterate_mem T hT hv n)]
theorem fork_desc_old {v u : ℕ} (hv : v ∈ T.V) : (T.fork l m s).Desc v u ↔ T.Desc v u := by
  unfold WTree.Desc; simp only [fork_iterate_old T l m s hT hv]
include hlV
theorem fork_desc_new {j u : ℕ} (hj : j ∈ T.forkLabels m) :
    (T.fork l m s).Desc j u ↔ u = j ∨ T.Desc l u := by
  constructor
  · rintro ⟨n, hn⟩
    cases n with
    | zero => left; exact hn.symm
    | succ n =>
      right
      rw [Function.iterate_succ_apply, fork_par_new T l m s hj, fork_iterate_old T l m s hT hlV] at hn
      exact ⟨n, hn⟩
  · rintro (rfl | ⟨n, hn⟩)
    · exact ⟨0, rfl⟩
    · refine ⟨n + 1, ?_⟩
      rw [Function.iterate_succ_apply, fork_par_new T l m s hj, fork_iterate_old T l m s hT hlV]
      exact hn
theorem fork_mass_old (w : ℕ → ℝ) {u : ℕ} (hu : u ∉ T.forkLabels m) :
    (T.fork l m s).mass w u = T.mass (merge T l m w) u := by
  unfold WTree.mass
  rw [fork_V, Finset.filter_union,
    Finset.sum_union (Finset.disjoint_filter_filter (disj_forkLabels T m))]
  have h1 : ∑ v ∈ T.V.filter (fun v => (T.fork l m s).Desc v u), w v =
      ∑ v ∈ T.V.filter (fun v => T.Desc v u), w v :=
    Finset.sum_congr (Finset.filter_congr (fun v hv => fork_desc_old T l m s hT hv)) (fun _ _ => rfl)
  have h2 : (T.forkLabels m).filter (fun v => (T.fork l m s).Desc v u) =
      if T.Desc l u then T.forkLabels m else ∅ := by
    ext j
    simp only [Finset.mem_filter]
    split_ifs with h
    · exact ⟨fun h' => h'.1, fun hj => ⟨hj, (fork_desc_new T l m s hT hlV hj).2 (Or.inr h)⟩⟩
    · simp only [Finset.notMem_empty, iff_false, not_and]
      intro hj hd
      rcases (fork_desc_new T l m s hT hlV hj).1 hd with rfl | h'
      · exact hu hj
      · exact h h'
  rw [h1, h2]
  have h3 : ∑ v ∈ T.V.filter (fun v => T.Desc v u), merge T l m w v =
      ∑ v ∈ T.V.filter (fun v => T.Desc v u), w v +
        (if T.Desc l u then ∑ j ∈ T.forkLabels m, w j else 0) := by
    unfold merge
    rw [Finset.sum_congr rfl (fun v hv => by rw [if_pos (Finset.mem_filter.1 hv).1]),
      Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp only [Finset.mem_filter, hlV, true_and]
  rw [h3]
  split_ifs <;> simp
theorem fork_mass_new (w : ℕ → ℝ) {j : ℕ} (hj : j ∈ T.forkLabels m) :
    (T.fork l m s).mass w j = w j := by
  unfold WTree.mass
  rw [Finset.sum_eq_single j]
  · intro v hv hvj
    exfalso
    rw [Finset.mem_filter, fork_V, Finset.mem_union] at hv
    rcases hv with ⟨hv | hv, hd⟩
    · rw [fork_desc_old T l m s hT hv] at hd
      exact not_mem_forkLabels T (desc_mem T hT hv hd) m hj
    · rcases (fork_desc_new T l m s hT hlV hv).1 hd with h | h
      · exact hvj h.symm
      · exact not_mem_forkLabels T (desc_mem T hT hlV h) m hj
  · intro h; exfalso; apply h
    rw [Finset.mem_filter, fork_V]; exact ⟨Finset.mem_union_right _ hj, desc_refl _ j⟩
omit hlV in
theorem fork_sum_erase (f : ℕ → ℝ) :
    ∑ u ∈ (T.fork l m s).V.erase (T.fork l m s).root, f u =
      ∑ u ∈ T.V.erase T.root, f u + ∑ j ∈ T.forkLabels m, f j := by
  rw [fork_V, fork_root]
  have : (T.V ∪ T.forkLabels m).erase T.root = T.V.erase T.root ∪ T.forkLabels m := by
    rw [Finset.erase_union_distrib, Finset.erase_eq_of_notMem (not_mem_forkLabels T (gt_root_mem T hT) m)]
  rw [this, Finset.sum_union (Finset.disjoint_of_subset_left (Finset.erase_subset _ _)
    (disj_forkLabels T m))]
theorem fork_Phi (k : ℕ) (w : ℕ → ℝ) :
    (T.fork l m s).Phi k w = ∑ u ∈ T.V.erase T.root, T.len u * T.mass (merge T l m w) u ^ pexp k +
      ∑ j ∈ T.forkLabels m, s * w j ^ pexp k := by
  unfold WTree.Phi
  rw [fork_sum_erase T l m s hT]
  congr 1
  · apply Finset.sum_congr rfl; intro u hu
    have hu' := Finset.mem_of_mem_erase hu
    rw [fork_len_old T l m s hu', fork_mass_old T l m s hT hlV w (not_mem_forkLabels T hu' m)]
  · apply Finset.sum_congr rfl; intro j hj
    rw [fork_len_new T l m s hj, fork_mass_new T l m s hT hlV w hj]
theorem fork_OT (a b : ℕ → ℝ) :
    (T.fork l m s).OT a b = ∑ u ∈ T.V.erase T.root,
        T.len u * |T.mass (merge T l m a) u - T.mass (merge T l m b) u| +
      ∑ j ∈ T.forkLabels m, s * |a j - b j| := by
  unfold WTree.OT
  rw [fork_sum_erase T l m s hT]
  congr 1
  · apply Finset.sum_congr rfl; intro u hu
    have hu' := Finset.mem_of_mem_erase hu
    rw [fork_len_old T l m s hu', fork_mass_old T l m s hT hlV a (not_mem_forkLabels T hu' m),
      fork_mass_old T l m s hT hlV b (not_mem_forkLabels T hu' m)]
  · apply Finset.sum_congr rfl; intro j hj
    rw [fork_len_new T l m s hj, fork_mass_new T l m s hT hlV a hj, fork_mass_new T l m s hT hlV b hj]
omit hT hlV in
theorem fork_children_old {v : ℕ} (hv : v ∈ T.V) (hvl : v ≠ l) :
    (T.fork l m s).children v = T.children v := by
  ext w
  simp only [WTree.children, Finset.mem_filter, fork_V, Finset.mem_union]
  constructor
  · rintro ⟨hw | hw, hne, hp⟩
    · exact ⟨hw, hne, by rw [fork_par_old T l m s hw] at hp; exact hp⟩
    · exfalso; rw [fork_par_new T l m s hw] at hp; exact hvl hp.symm
  · rintro ⟨hw, hne, hp⟩
    exact ⟨Or.inl hw, hne, by rw [fork_par_old T l m s hw]; exact hp⟩
omit hT in
theorem fork_children_new {j : ℕ} (hj : j ∈ T.forkLabels m) (hT' : ∀ v ∈ T.V, T.par v ∈ T.V) :
    (T.fork l m s).children j = ∅ := by
  ext w
  simp only [WTree.children, Finset.mem_filter, fork_V, Finset.mem_union, Finset.notMem_empty,
    iff_false, not_and]
  rintro (hw | hw) _ hp
  · rw [fork_par_old T l m s hw] at hp
    exact not_mem_forkLabels T (hT' w hw) m (hp ▸ hj)
  · rw [fork_par_new T l m s hw] at hp
    exact not_mem_forkLabels T hlV m (hp ▸ hj)
omit hT in
theorem forkLabels_sub_children : T.forkLabels m ⊆ (T.fork l m s).children l := by
  intro j hj
  simp only [WTree.children, Finset.mem_filter, fork_V, Finset.mem_union]
  refine ⟨Or.inr hj, ?_, fork_par_new T l m s hj⟩
  intro h; subst h; exact not_mem_forkLabels T hlV m hj
theorem fork_mem_leaves (hm : 1 ≤ m) (v : ℕ) :
    v ∈ (T.fork l m s).leaves ↔ (v ∈ T.leaves ∧ v ≠ l) ∨ v ∈ T.forkLabels m := by
  have hpar : ∀ v ∈ T.V, T.par v ∈ T.V := fun v hv => gt_par_mem T hT hv
  by_cases hvN : v ∈ T.forkLabels m
  · simp only [hvN, or_true, iff_true]
    simp only [WTree.leaves, Finset.mem_filter, fork_V, Finset.mem_union]
    exact ⟨Or.inr hvN, fork_children_new T l m s hlV hvN hpar⟩
  · simp only [hvN, or_false]
    by_cases hvV : v ∈ T.V
    · by_cases hvl : v = l
      · subst hvl
        simp only [ne_eq, not_true_eq_false, and_false, iff_false]
        simp only [WTree.leaves, Finset.mem_filter, not_and]
        intro _ h
        have hsub := forkLabels_sub_children T v m s hlV
        rw [h] at hsub
        have := Finset.card_le_card hsub
        rw [card_forkLabels] at this; simp at this; omega
      · simp only [WTree.leaves, Finset.mem_filter, fork_V, Finset.mem_union,
          fork_children_old T l m s hvV hvl, hvV, true_or, true_and, ne_eq, hvl, not_false_eq_true,
          and_true]
    · simp only [WTree.leaves, Finset.mem_filter, fork_V, Finset.mem_union, hvV, hvN, or_self,
        false_and]
theorem fork_isGameTree (hm : 2 ≤ m) {s : ℝ} (hs : 0 < s) : (T.fork l m s).IsGameTree := by
  obtain ⟨dep, h0, hd⟩ := gt_depth T hT
  have hrV := gt_root_mem T hT
  have hpm : ∀ v ∈ (T.fork l m s).V, (T.fork l m s).par v ∈ (T.fork l m s).V := by
    intro v hv
    rw [fork_V, Finset.mem_union] at hv
    rw [fork_V]
    rcases hv with hv | hv
    · rw [fork_par_old T l m s hv]; exact Finset.mem_union_left _ (gt_par_mem T hT hv)
    · rw [fork_par_new T l m s hv]; exact Finset.mem_union_left _ hlV
  let D : ℕ → ℕ := fun v => if v ∈ T.forkLabels m then dep l + 1 else dep v
  refine ⟨⟨{ root := ⟨T.root, Finset.mem_union_left _ hrV⟩,
             parent := fun v => ⟨(T.fork l m s).par v.1, hpm v.1 v.2⟩,
             depth := fun v => D v.1,
             parent_root := ?_,
             depth_root := ?_,
             depth_parent := ?_,
             W := fun v => (T.fork l m s).len v.1,
             W_pos := ?_ }, ⟨rfl, fun v => rfl, fun v _ => rfl⟩⟩, ?_⟩
  · apply Subtype.ext
    show (T.fork l m s).par T.root = T.root
    rw [fork_par_old T l m s hrV, gt_par_root T hT]
  · show D T.root = 0
    simp only [D, not_mem_forkLabels T hrV m, if_false, h0]
  · intro v hv
    have hv' : v.1 ≠ T.root := fun h => hv (Subtype.ext h)
    show D ((T.fork l m s).par v.1) + 1 = D v.1
    have h2 : v.1 ∈ T.V ∪ T.forkLabels m := v.2
    rw [Finset.mem_union] at h2
    rcases h2 with h2 | h2
    · rw [fork_par_old T l m s h2]
      simp only [D, not_mem_forkLabels T h2 m, not_mem_forkLabels T (gt_par_mem T hT h2) m, if_false]
      exact hd _ h2 hv'
    · rw [fork_par_new T l m s h2]
      simp only [D, not_mem_forkLabels T hlV m, h2, if_false, if_true]
  · intro v hv
    have hv' : v.1 ≠ T.root := fun h => hv (Subtype.ext h)
    show 0 < (T.fork l m s).len v.1
    have h2 : v.1 ∈ T.V ∪ T.forkLabels m := v.2
    rw [Finset.mem_union] at h2
    rcases h2 with h2 | h2
    · rw [fork_len_old T l m s h2]; exact gt_len_pos T hT h2 hv'
    · rw [fork_len_new T l m s h2]; exact hs
  · intro v hv hvr hvleaf
    rw [fork_mem_leaves T l m s hT hlV (by omega)] at hvleaf
    push Not at hvleaf
    rw [fork_V, Finset.mem_union] at hv
    have hvV : v ∈ T.V := hv.resolve_right hvleaf.2
    by_cases hvl : v = l
    · subst hvl
      have := Finset.card_le_card (forkLabels_sub_children T v m s hlV)
      rw [card_forkLabels] at this; omega
    · rw [fork_children_old T l m s hvV hvl]
      exact hT.branching v hvV hvr (fun h => hvl (hvleaf.1 h))
end
end CollectiveTreeExploration.Async.INT


namespace CollectiveTreeExploration.Async.INT
open scoped BigOperators
open CollectiveTreeExploration.Async
open Classical
theorem setLen_leaves (T : WTree) (l : ℕ) (L : ℝ) : (T.setLen l L).leaves = T.leaves := rfl
theorem Phi_setLen (k : ℕ) (T : WTree) (l : ℕ) (hl : l ∈ T.V.erase T.root) (L : ℝ) (y : ℕ → ℝ) :
    (T.setLen l L).Phi k y = ∑ u ∈ T.V.erase T.root, T.len u * T.mass y u ^ pexp k +
      (L - T.len l) * T.mass y l ^ pexp k := by
  show ∑ u ∈ T.V.erase T.root, (T.setLen l L).len u * (T.mass y u) ^ pexp k = _
  have h : ∀ u, (T.setLen l L).len u = T.len u + (if u = l then L - T.len l else 0) := by
    intro u; by_cases h : u = l
    · subst h; rw [setLen_len_self]; simp
    · rw [setLen_len_ne T l L h]; simp [h]
  simp only [h, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul]
  rw [Finset.sum_ite_eq', if_pos hl]
theorem power_mean {k : ℕ} (hk : 2 ≤ k) (N : Finset ℕ) {m : ℕ} (hN : N.card = m) (hm : 1 ≤ m)
    (w : ℕ → ℝ) (hw : ∀ j ∈ N, 0 ≤ w j) :
    (∑ j ∈ N, w j) ^ pexp k / (m : ℝ) ^ eps k ≤ ∑ j ∈ N, w j ^ pexp k := by
  have hmr : (0:ℝ) < m := by exact_mod_cast hm
  have hp : 1 ≤ pexp k := by unfold pexp; linarith [eps_pos hk]
  have hsum : ∑ _j ∈ N, (1 / (m:ℝ)) = 1 := by
    rw [Finset.sum_const, hN, nsmul_eq_mul]; field_simp
  have h := Real.rpow_arith_mean_le_arith_mean_rpow N (fun _ => 1 / (m:ℝ)) w
    (fun _ _ => by positivity) hsum hw hp
  rw [← Finset.mul_sum, ← Finset.mul_sum] at h
  have hS : 0 ≤ ∑ j ∈ N, w j := Finset.sum_nonneg hw
  rw [Real.mul_rpow (by positivity) hS] at h
  have hme : 0 < (m:ℝ) ^ eps k := Real.rpow_pos_of_pos hmr _
  have hmp : (1 / (m:ℝ)) ^ pexp k = 1 / ((m:ℝ) * (m:ℝ) ^ eps k) := by
    rw [Real.div_rpow zero_le_one hmr.le, Real.one_rpow, rpow_pexp hmr]
  rw [hmp] at h
  have h2 := mul_le_mul_of_nonneg_right h (le_of_lt (mul_pos hmr hme))
  have e1 : 1 / ((m:ℝ) * (m:ℝ) ^ eps k) * (∑ j ∈ N, w j) ^ pexp k * ((m:ℝ) * (m:ℝ) ^ eps k) =
      (∑ j ∈ N, w j) ^ pexp k := by field_simp
  have e2 : 1 / (m:ℝ) * (∑ j ∈ N, w j ^ pexp k) * ((m:ℝ) * (m:ℝ) ^ eps k) =
      (∑ j ∈ N, w j ^ pexp k) * (m:ℝ) ^ eps k := by field_simp
  rw [e1, e2] at h2
  rw [div_le_iff₀ hme]; exact h2
theorem rpow_eps_le {k m : ℕ} (hk : 2 ≤ k) (hm : 1 ≤ m) (hmk : (m:ℝ) ≤ 2 * k) :
    (m : ℝ) ^ eps k ≤ 4 / 3 := by
  have hkr : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hmr : (0:ℝ) < m := by exact_mod_cast hm
  have h1 : (m:ℝ) ^ eps k ≤ (2 * (k:ℝ)) ^ eps k := Real.rpow_le_rpow hmr.le hmk (eps_pos hk).le
  have h2 : (2 * (k:ℝ)) ^ eps k = 4 / 3 := by
    rw [Real.rpow_def_of_pos (by linarith)]
    unfold eps
    rw [mul_div_cancel₀ _ (log2k_pos hk).ne', Real.exp_log (by norm_num)]
  linarith
theorem Kp43_le {k : ℕ} (hk : 2 ≤ k) : 4 / 3 * Kp k ≤ 32 * Real.log (2 * (k : ℝ)) / eps k := by
  have he := eps_pos hk
  have he1 := eps_le_one hk
  have hkr : (2:ℝ) ≤ k := by exact_mod_cast hk
  have h1 : Real.log 2 ≤ Real.log (2 * (k : ℝ)) := Real.log_le_log (by norm_num) (by linarith)
  have h2 := Real.log_two_gt_d9
  have h3 : Real.log (2 * (k : ℝ)) ≤ Real.log (2 * (k : ℝ)) / eps k := by
    rw [le_div_iff₀ he]; nlinarith
  unfold Kp
  have : 32 * Real.log (2 * (k : ℝ)) / eps k = 32 * (Real.log (2 * (k : ℝ)) / eps k) := by ring
  have : 4 * Real.log (2 * (k : ℝ)) / eps k = 4 * (Real.log (2 * (k : ℝ)) / eps k) := by ring
  nlinarith
theorem two_le_C {k : ℕ} (hk : 2 ≤ k) : 2 ≤ 32 * Real.log (2 * (k : ℝ)) / eps k := by
  have := Kp43_le hk
  have h := Kp_pos hk
  unfold Kp at this
  have : 0 ≤ 4 * Real.log (2 * (k : ℝ)) / eps k := by
    have := log2k_pos hk; have := eps_pos hk; positivity
  nlinarith
noncomputable def Lf (k m : ℕ) (T : WTree) (l : ℕ) (s : ℝ) : ℝ := T.len l + s / (m : ℝ) ^ eps k
noncomputable def zsplit (k m : ℕ) (T : WTree) (l : ℕ) (s : ℝ) (v : ℕ) : ℝ :=
  if v ∈ T.forkLabels m then Y k T l (Lf k m T l s) l / m
  else if v = l then 0 else Y k T l (Lf k m T l s) v
section
variable (k : ℕ) (hk : 2 ≤ k) (T : WTree) (hT : T.IsGameTree) (l : ℕ) (hl : l ∈ T.leaves)
  (m : ℕ) (hm : 2 ≤ m)
include hk hT hl hm
theorem fracMin_new_zero {j : ℕ} (hj : j ∈ T.forkLabels m) : T.fracMin k j = 0 := by
  apply (Aux.fracMin_static k hk T hT).1.1.1 j
  intro h; exact not_mem_forkLabels T (leaf_mem T h) m hj
theorem merge_fracMin : merge T l m (T.fracMin k) = T.fracMin k := by
  funext v
  unfold merge
  split_ifs with hv hvl
  · rw [Finset.sum_eq_zero (fun j hj => fracMin_new_zero k hk T hT l hl m hm hj), add_zero]
  · rw [add_zero]
  · symm; apply (Aux.fracMin_static k hk T hT).1.1.1 v
    intro h; exact hv (leaf_mem T h)
theorem leaves_fork_eq (s : ℝ) :
    (T.fork l m s).leaves = T.leaves.erase l ∪ T.forkLabels m := by
  ext v
  rw [fork_mem_leaves T l m s hT (leaf_mem T hl) (by omega), Finset.mem_union, Finset.mem_erase]
  tauto
theorem sum_leaves_fork (s : ℝ) (w : ℕ → ℝ) :
    ∑ v ∈ (T.fork l m s).leaves, w v = ∑ v ∈ T.leaves, merge T l m w v - w l := by
  rw [leaves_fork_eq k hk T hT l hl m hm s, Finset.sum_union
    (Finset.disjoint_of_subset_left (fun v hv => leaf_mem T (Finset.mem_of_mem_erase hv))
      (disj_forkLabels T m)), Finset.sum_erase_eq_sub hl]
  have : ∑ v ∈ T.leaves, merge T l m w v = ∑ v ∈ T.leaves, w v + ∑ j ∈ T.forkLabels m, w j := by
    unfold merge
    rw [Finset.sum_congr rfl (fun v hv => by rw [if_pos (leaf_mem T hv)]),
      Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos hl]
  rw [this]; ring
theorem l_not_fork_leaf (s : ℝ) : l ∉ (T.fork l m s).leaves := by
  rw [fork_mem_leaves T l m s hT (leaf_mem T hl) (by omega)]
  push Not
  exact ⟨fun _ => rfl, not_mem_forkLabels T (leaf_mem T hl) m⟩
theorem merge_fracConfig (s L : ℝ) (w : ℕ → ℝ) (hw : (T.fork l m s).IsFracConfig k w) :
    (T.setLen l L).IsFracConfig k (merge T l m w) := by
  obtain ⟨h0, hnn, hsum⟩ := hw
  have hwl : w l = 0 := h0 l (l_not_fork_leaf k hk T hT l hl m hm s)
  refine ⟨?_, ?_, ?_⟩
  · intro v hv
    rw [setLen_leaves] at hv
    unfold merge
    split_ifs with hvV hvl
    · exact absurd (hvl ▸ hl) hv
    · rw [add_zero]; apply h0
      rw [fork_mem_leaves T l m s hT (leaf_mem T hl) (by omega)]
      push Not
      exact ⟨fun h => absurd h hv, not_mem_forkLabels T hvV m⟩
    · rfl
  · intro v; unfold merge
    split_ifs
    · have := Finset.sum_nonneg (fun j (_ : j ∈ T.forkLabels m) => hnn j); linarith [hnn v]
    · linarith [hnn v]
    · exact le_rfl
  · rw [setLen_leaves]
    have := sum_leaves_fork k hk T hT l hl m hm s w
    rw [hsum, hwl] at this; linarith
variable (hlr : l ≠ T.root)
include hlr
theorem Lf_pos {s : ℝ} (hs : 0 ≤ s) : T.len l ≤ Lf k m T l s := by
  unfold Lf
  have : 0 ≤ s / (m:ℝ) ^ eps k := div_nonneg hs (Real.rpow_nonneg (by positivity) _)
  linarith
theorem Y_fracConfig {L : ℝ} (hL : 0 < L) : (T.setLen l L).IsFracConfig k (Y k T l L) :=
  (Aux.fracMin_static k hk (T.setLen l L) (setLen_isGameTree T hT l hL)).1.1
theorem merge_zsplit {s : ℝ} (hs : 0 ≤ s) : merge T l m (zsplit k m T l s) = Y k T l (Lf k m T l s) := by
  have hL : 0 < Lf k m T l s := lt_of_lt_of_le (len_pos_l k hk T hT l hl hlr) (Lf_pos k hk T hT l hl m hm hlr hs)
  have hmr : (m:ℝ) ≠ 0 := by have : (2:ℝ) ≤ m := by exact_mod_cast hm
                             linarith
  funext v
  unfold merge
  by_cases hvV : v ∈ T.V
  · have hvN := not_mem_forkLabels T hvV m
    rw [if_pos hvV]
    by_cases hvl : v = l
    · subst hvl
      rw [if_pos rfl]
      unfold zsplit
      rw [if_neg hvN, if_pos rfl, zero_add, Finset.sum_congr rfl (fun j hj => if_pos hj), Finset.sum_const,
        card_forkLabels, nsmul_eq_mul]
      field_simp
    · rw [if_neg hvl, add_zero]
      unfold zsplit
      rw [if_neg hvN, if_neg hvl]
  · rw [if_neg hvV]
    symm; apply (Y_fracConfig k hk T hT l hl m hm hlr hL).1 v
    intro h; exact hvV (leaf_mem T h)
theorem zsplit_fracConfig {s : ℝ} (hs : 0 ≤ s) :
    (T.fork l m s).IsFracConfig k (zsplit k m T l s) := by
  have hL : 0 < Lf k m T l s := lt_of_lt_of_le (len_pos_l k hk T hT l hl hlr) (Lf_pos k hk T hT l hl m hm hlr hs)
  obtain ⟨h0, hnn, hsum⟩ := Y_fracConfig k hk T hT l hl m hm hlr hL
  have hmr : (0:ℝ) < m := by have : (2:ℝ) ≤ m := by exact_mod_cast hm
                             linarith
  refine ⟨?_, ?_, ?_⟩
  · intro v hv
    rw [fork_mem_leaves T l m s hT (leaf_mem T hl) (by omega)] at hv
    push Not at hv
    unfold zsplit
    rw [if_neg hv.2]
    split_ifs with hvl
    · rfl
    · exact h0 v (fun h => hvl (hv.1 h))
  · intro v; unfold zsplit
    split_ifs
    · exact div_nonneg (hnn l) hmr.le
    · exact le_rfl
    · exact hnn v
  · rw [sum_leaves_fork k hk T hT l hl m hm s, merge_zsplit k hk T hT l hl m hm hlr hs]
    have : zsplit k m T l s l = 0 := by
      unfold zsplit; rw [if_neg (not_mem_forkLabels T (leaf_mem T hl) m), if_pos rfl]
    rw [this, sub_zero]; exact hsum
theorem Phi_fork_zsplit {s : ℝ} (hs : 0 ≤ s) :
    (T.fork l m s).Phi k (zsplit k m T l s) =
      (T.setLen l (Lf k m T l s)).Phi k (Y k T l (Lf k m T l s)) := by
  have hL : 0 < Lf k m T l s := lt_of_lt_of_le (len_pos_l k hk T hT l hl hlr) (Lf_pos k hk T hT l hl m hm hlr hs)
  have hmr : (0:ℝ) < m := by have : (2:ℝ) ≤ m := by exact_mod_cast hm
                             linarith
  have hlE : l ∈ T.V.erase T.root := Finset.mem_erase.2 ⟨hlr, leaf_mem T hl⟩
  rw [fork_Phi T l m s hT (leaf_mem T hl), Phi_setLen k T l hlE, merge_zsplit k hk T hT l hl m hm hlr hs,
    mass_leaf T hT _ hl]
  congr 1
  rw [Finset.sum_congr rfl (fun j hj => by rw [show zsplit k m T l s j = Y k T l (Lf k m T l s) l / m from
    if_pos hj]), Finset.sum_const, card_forkLabels, nsmul_eq_mul]
  have hy : 0 ≤ Y k T l (Lf k m T l s) l := Y_nonneg k hk T hT l hl hlr hL l
  rw [Real.div_rpow hy hmr.le, rpow_pexp (k := k) hmr]
  unfold Lf
  have hme : 0 < (m:ℝ) ^ eps k := Real.rpow_pos_of_pos hmr _
  field_simp
  ring
theorem Phi_fork_ge {s : ℝ} (hs : 0 ≤ s) (w : ℕ → ℝ) (hw : (T.fork l m s).IsFracConfig k w) :
    (T.setLen l (Lf k m T l s)).Phi k (merge T l m w) ≤ (T.fork l m s).Phi k w := by
  have hlE : l ∈ T.V.erase T.root := Finset.mem_erase.2 ⟨hlr, leaf_mem T hl⟩
  have hwl : w l = 0 := hw.1 l (l_not_fork_leaf k hk T hT l hl m hm s)
  rw [fork_Phi T l m s hT (leaf_mem T hl), Phi_setLen k T l hlE, mass_leaf T hT _ hl]
  apply add_le_add le_rfl
  have hml : merge T l m w l = ∑ j ∈ T.forkLabels m, w j := by
    unfold merge; rw [if_pos (leaf_mem T hl), if_pos rfl, hwl, zero_add]
  rw [hml, ← Finset.mul_sum]
  have hpm := power_mean hk (T.forkLabels m) (card_forkLabels T m) (by omega) w
    (fun j _ => hw.2.1 j)
  unfold Lf
  rw [add_sub_cancel_left, div_mul_eq_mul_div, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hpm hs
theorem fork_fracMin_eq {s : ℝ} (hs : 0 < s) : (T.fork l m s).fracMin k = zsplit k m T l s := by
  have hL : 0 < Lf k m T l s := lt_of_lt_of_le (len_pos_l k hk T hT l hl hlr) (Lf_pos k hk T hT l hl m hm hlr hs.le)
  have hF := fork_isGameTree T l m hT (leaf_mem T hl) hm hs
  have hz : (T.fork l m s).IsFracMinimizer k (zsplit k m T l s) := by
    refine ⟨zsplit_fracConfig k hk T hT l hl m hm hlr hs.le, fun w hw => ?_⟩
    rw [Phi_fork_zsplit k hk T hT l hl m hm hlr hs.le]
    have hmin := (Aux.fracMin_static k hk (T.setLen l (Lf k m T l s)) (setLen_isGameTree T hT l hL)).1.2
      (merge T l m w) (merge_fracConfig k hk T hT l hl m hm s _ w hw)
    exact le_trans hmin (Phi_fork_ge k hk T hT l hl m hm hlr hs.le w hw)
  exact ((Aux.fracMin_static k hk _ hF).2.1 _ hz).symm
end
section
variable (k : ℕ) (hk : 2 ≤ k) (T : WTree) (hT : T.IsGameTree) (l : ℕ) (hl : l ∈ T.leaves)
  (hlr : l ≠ T.root)
include hk hT hl hlr
theorem integral_ge {a b : ℝ} (ha : T.len l ≤ a) (hab : a ≤ b) :
    (b - a) * Y k T l b l ≤ ∫ t in a..b, Yc k T l t := by
  have hL0 := len_pos_l k hk T hT l hl hlr
  have ha0 : 0 < a := lt_of_lt_of_le hL0 ha
  have hcont := continuous_Yc k hk T hT l hl hlr
  have hc : ∫ t in a..b, Y k T l b l = (b - a) * Y k T l b l := by simp
  rw [← hc]
  apply intervalIntegral.integral_mono_on hab intervalIntegrable_const (hcont.intervalIntegrable a b)
  intro t ht
  rw [Yc_eq k hk T hT l hl hlr (le_trans ha ht.1)]
  have hm := monotoneOn_sgn_mass k hk T hT l hl hlr (leaf_mem T hl) (lt_of_lt_of_le ha0 ht.1)
    (lt_of_lt_of_le ha0 hab) ht.2
  simp only [sgn_l k hk T hT l hl hlr, mass_leaf T hT _ hl] at hm
  linarith
theorem OT_T_nonneg (y y' : ℕ → ℝ) : 0 ≤ T.OT y y' := by
  apply Finset.sum_nonneg
  intro u hu
  exact mul_nonneg (gt_len_nonneg T hT (Finset.mem_of_mem_erase hu) (Finset.ne_of_mem_erase hu))
    (abs_nonneg _)
theorem fork_bound_nonroot (hy0 : ∀ ℓ ∈ T.leaves, (1 / 2 : ℝ) ≤ T.fracMin k ℓ) (m : ℕ) (hm : 2 ≤ m)
    (δ : ℝ) (hδ : 0 < δ)
    (hyf : ∀ s ∈ Set.Ioc (0 : ℝ) δ, ∀ ℓ ∈ (T.fork l m s).leaves,
      (1 / 2 : ℝ) ≤ (T.fork l m s).fracMin k ℓ) :
    (T.fork l m δ).OT (T.fracMin k) ((T.fork l m δ).fracMin k) ≤
      32 * Real.log (2 * (k : ℝ)) / eps k *
        ((T.fork l m δ).Phi k ((T.fork l m δ).fracMin k) - T.Phi k (T.fracMin k)) := by
  have hL0 := len_pos_l k hk T hT l hl hlr
  have hmr : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hmpos : (0:ℝ) < m := by linarith
  have hme : 0 < (m:ℝ) ^ eps k := Real.rpow_pos_of_pos hmpos _
  have hτ0 : 0 ≤ δ / (m:ℝ) ^ eps k := (div_pos hδ hme).le
  have hLf : Lf k m T l δ = T.len l + δ / (m:ℝ) ^ eps k := rfl
  have hL1pos : 0 < T.len l + δ / (m:ℝ) ^ eps k := by linarith
  have hFeq := fork_fracMin_eq k hk T hT l hl m hm hlr hδ
  have hj0 : T.fresh ∈ T.forkLabels m := (mem_forkLabels T m _).2 ⟨le_rfl, by omega⟩
  have hnew : ∀ σ ∈ Set.Ioc (0:ℝ) δ, (m:ℝ) / 2 ≤ Y k T l (Lf k m T l σ) l := by
    intro σ hσ
    have h := hyf σ hσ T.fresh
      ((fork_mem_leaves T l m σ hT (leaf_mem T hl) (by omega) _).2 (Or.inr hj0))
    rw [fork_fracMin_eq k hk T hT l hl m hm hlr hσ.1] at h
    unfold zsplit at h; rw [if_pos hj0] at h
    rw [le_div_iff₀ hmpos] at h; linarith
  have hyl : ∀ s ∈ Set.Ico 0 (δ / (m:ℝ) ^ eps k), (1 / 2 : ℝ) ≤ (T.elongAt l s).fracMin k l := by
    intro s hs
    rcases eq_or_lt_of_le hs.1 with h | h
    · subst h; rw [elongAt_eq, add_zero, setLen_self]; exact hy0 l hl
    · have hσ : s * (m:ℝ) ^ eps k ∈ Set.Ioc (0:ℝ) δ := by
        refine ⟨mul_pos h hme, ?_⟩
        have := hs.2; rw [lt_div_iff₀ hme] at this; linarith
      have h1 := hnew _ hσ
      have e : Lf k m T l (s * (m:ℝ) ^ eps k) = T.len l + s := by
        unfold Lf; field_simp
      rw [e] at h1
      rw [elongAt_eq]
      show (1/2:ℝ) ≤ Y k T l (T.len l + s) l
      linarith
  have hmain := elong_main k hk T hT l hl hlr hy0 hτ0 hyl
  have hyk : Y k T l (T.len l + δ / (m:ℝ) ^ eps k) l ≤ k := by
    have hc := Y_fracConfig k hk T hT l hl m hm hlr hL1pos
    rw [← hc.2.2]
    exact Finset.single_le_sum (f := Y k T l (T.len l + δ / (m:ℝ) ^ eps k)) (fun i _ => hc.2.1 i) hl
  have hmk : (m:ℝ) ≤ 2 * k := by
    have := hnew δ ⟨hδ, le_rfl⟩; rw [hLf] at this; linarith
  have hm43 := rpow_eps_le hk (by omega) hmk
  have hy : 0 ≤ Y k T l (T.len l + δ / (m:ℝ) ^ eps k) l := Y_nonneg k hk T hT l hl hlr hL1pos l
  have hOT : (T.fork l m δ).OT (T.fracMin k) ((T.fork l m δ).fracMin k) =
      T.OT (T.fracMin k) (Y k T l (T.len l + δ / (m:ℝ) ^ eps k)) +
        δ * Y k T l (T.len l + δ / (m:ℝ) ^ eps k) l := by
    rw [hFeq, fork_OT T l m δ hT (leaf_mem T hl), merge_fracMin k hk T hT l hl m hm,
      merge_zsplit k hk T hT l hl m hm hlr hδ.le, hLf]
    congr 1
    rw [Finset.sum_congr rfl (fun j hj => by
      rw [fracMin_new_zero k hk T hT l hl m hm hj,
        show zsplit k m T l δ j = Y k T l (Lf k m T l δ) l / m from if_pos hj]),
      Finset.sum_const, card_forkLabels, nsmul_eq_mul, hLf, zero_sub, abs_neg,
      abs_of_nonneg (div_nonneg hy hmpos.le)]
    field_simp
  have hPhi : (T.fork l m δ).Phi k ((T.fork l m δ).fracMin k) =
      Phf k T l (T.len l + δ / (m:ℝ) ^ eps k) := by
    rw [hFeq, Phi_fork_zsplit k hk T hT l hl m hm hlr hδ.le, hLf]; rfl
  rw [hOT, hPhi, ← Phf_len k hk T hT l hl hlr]
  have hQ := OT_le_Q k hk T hT l hl hlr (a := T.len l) (b := T.len l + δ / (m:ℝ) ^ eps k) le_rfl
    (by linarith)
  rw [setLen_self, Y_len k hk T hT l hl hlr] at hQ
  have hOT0 := OT_T_nonneg k hk T hT l hl hlr (T.fracMin k) (Y k T l (T.len l + δ / (m:ℝ) ^ eps k))
  have hI := integral_ge k hk T hT l hl hlr (a := T.len l) (b := T.len l + δ / (m:ℝ) ^ eps k) le_rfl
    (by linarith)
  rw [add_sub_cancel_left] at hI
  have hdy : δ * Y k T l (T.len l + δ / (m:ℝ) ^ eps k) l =
      (m:ℝ) ^ eps k * (δ / (m:ℝ) ^ eps k * Y k T l (T.len l + δ / (m:ℝ) ^ eps k) l) := by
    field_simp
  have hty : 0 ≤ δ / (m:ℝ) ^ eps k * Y k T l (T.len l + δ / (m:ℝ) ^ eps k) l := mul_nonneg hτ0 hy
  have h1 : δ * Y k T l (T.len l + δ / (m:ℝ) ^ eps k) l ≤
      4 / 3 * ∫ t in T.len l..T.len l + δ / (m:ℝ) ^ eps k, Yc k T l t := by
    rw [hdy]
    calc (m:ℝ) ^ eps k * (δ / (m:ℝ) ^ eps k * Y k T l (T.len l + δ / (m:ℝ) ^ eps k) l)
        ≤ 4 / 3 * (δ / (m:ℝ) ^ eps k * Y k T l (T.len l + δ / (m:ℝ) ^ eps k) l) :=
          mul_le_mul_of_nonneg_right hm43 hty
      _ ≤ _ := mul_le_mul_of_nonneg_left hI (by norm_num)
  have hPm := monotoneOn_Phf k hk T hT l hl hlr (show T.len l ∈ Set.Ioi (0:ℝ) from hL0)
    (show T.len l + δ / (m:ℝ) ^ eps k ∈ Set.Ioi (0:ℝ) from hL1pos) (by linarith)
  have hK := Kp43_le hk
  have hKp := Kp_pos hk
  have hD : 0 ≤ Phf k T l (T.len l + δ / (m:ℝ) ^ eps k) - Phf k T l (T.len l) := sub_nonneg.2 hPm
  have h2 : 4 / 3 * Kp k * (Phf k T l (T.len l + δ / (m:ℝ) ^ eps k) - Phf k T l (T.len l)) ≤
      32 * Real.log (2 * (k : ℝ)) / eps k *
        (Phf k T l (T.len l + δ / (m:ℝ) ^ eps k) - Phf k T l (T.len l)) :=
    mul_le_mul_of_nonneg_right hK hD
  nlinarith
end
theorem fork_bound_root (k : ℕ) (hk : 2 ≤ k) (T : WTree) (hT : T.IsGameTree) (l m : ℕ)
    (hl : l ∈ T.leaves) (hlr : l = T.root) (hm : 2 ≤ m) (δ : ℝ) (hδ : 0 < δ)
    (hyf : ∀ s ∈ Set.Ioc (0 : ℝ) δ, ∀ ℓ ∈ (T.fork l m s).leaves,
      (1 / 2 : ℝ) ≤ (T.fork l m s).fracMin k ℓ) :
    (T.fork l m δ).OT (T.fracMin k) ((T.fork l m δ).fracMin k) ≤
      32 * Real.log (2 * (k : ℝ)) / eps k *
        ((T.fork l m δ).Phi k ((T.fork l m δ).fracMin k) - T.Phi k (T.fracMin k)) := by
  have hlV := leaf_mem T hl
  have hE : T.V.erase T.root = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]; intro u hu
    have huV := Finset.mem_of_mem_erase hu
    have hur := Finset.ne_of_mem_erase hu
    obtain ⟨w, hw, -⟩ := desc_child T hT huV (desc_root T hT huV) hur
    have : T.children T.root = ∅ := by rw [← hlr]; exact (Finset.mem_filter.1 hl).2
    rw [this] at hw; exact Finset.notMem_empty _ hw
  have hζ : ∀ j ∈ T.forkLabels m, (1/2 : ℝ) ≤ (T.fork l m δ).fracMin k j := fun j hj =>
    hyf δ ⟨hδ, le_rfl⟩ j ((fork_mem_leaves T l m δ hT hlV (by omega) j).2 (Or.inr hj))
  have hT0 : T.Phi k (T.fracMin k) = 0 := by unfold WTree.Phi; rw [hE, Finset.sum_empty]
  rw [fork_OT T l m δ hT hlV, fork_Phi T l m δ hT hlV, hE, Finset.sum_empty, Finset.sum_empty,
    zero_add, zero_add, hT0, sub_zero, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  have hz := hζ j hj
  rw [fracMin_new_zero k hk T hT l hl m hm hj, zero_sub, abs_neg, abs_of_nonneg (by linarith)]
  have hzp : (T.fork l m δ).fracMin k j ≤ 2 * (T.fork l m δ).fracMin k j ^ pexp k := by
    rw [rpow_pexp (by linarith)]; nlinarith [half_le_rpow_eps hk hz]
  have hC := two_le_C hk
  have hp0 : 0 ≤ (T.fork l m δ).fracMin k j ^ pexp k := Real.rpow_nonneg (by linarith) _
  have h1 := mul_le_mul_of_nonneg_left hzp hδ.le
  have h2 : 2 * (δ * (T.fork l m δ).fracMin k j ^ pexp k) ≤
      32 * Real.log (2 * (k : ℝ)) / eps k * (δ * (T.fork l m δ).fracMin k j ^ pexp k) :=
    mul_le_mul_of_nonneg_right hC (mul_nonneg hδ.le hp0)
  linarith
end CollectiveTreeExploration.Async.INT


open scoped BigOperators ENNReal
open CollectiveTreeExploration.Async
theorem solution (k : ℕ) (hk : 2 ≤ k) (T : WTree) (hT : T.IsGameTree) (l m : ℕ)
    (hl : l ∈ T.leaves) (hm : 2 ≤ m) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hy0 : ∀ ℓ ∈ T.leaves, (1 / 2 : ℝ) ≤ T.fracMin k ℓ)
    (hyf : ∀ s ∈ Set.Ioc (0 : ℝ) δ, ∀ ℓ ∈ (T.fork l m s).leaves,
      (1 / 2 : ℝ) ≤ (T.fork l m s).fracMin k ℓ) :
    (T.fork l m δ).OT (T.fracMin k) ((T.fork l m δ).fracMin k) ≤
      32 * Real.log (2 * (k : ℝ)) / eps k *
        ((T.fork l m δ).Phi k ((T.fork l m δ).fracMin k) - T.Phi k (T.fracMin k)) := by
  by_cases hlr : l = T.root
  · exact INT.fork_bound_root k hk T hT l m hl hlr hm δ hδ hyf
  · exact INT.fork_bound_nonroot k hk T hT l hl hlr hy0 m hm δ hδ hyf
