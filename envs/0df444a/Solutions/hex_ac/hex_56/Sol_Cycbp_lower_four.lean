-- Prove2me | solution 1 for Cycbp.lower_four
-- status  : ACCEPTED   (prove)
-- author  : @Alejandro Lizardi
-- created : 2026-12-11T15:38:16.740335+00:00
-- url     : https://prove2.me/submissions/d58c1c56-3251-4b9b-ae18-f29acdf3d857

import Definitions.hex_88.hex_46.Def_Cycbp_ChordBase
import Definitions.hex_e6.hex_c7.Def_Cycbp_LemmaC
import Definitions.hex_ab.hex_1f.Def_FMS1_Even_RE
import Definitions.hex_f9.hex_7e.Def_FMS1_Even_Lower_StepOdd
import Definitions.hex_bd.hex_df.Def_FMS1_Even_Lower_Present
import Definitions.hex_cc.hex_fd.Def_FMS1_Even_Upper_NonBip_RepSum
import Theorems.hex_69.hex_e3.Thm_Cycbp_step_map
import Theorems.hex_2f.hex_dc.Thm_Cycbp_pd_absent
import Theorems.hex_e5.hex_e2.Thm_Cycbp_nonbip_four_top
import Mathlib.Tactic.LinearCombination
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Data.Fintype.Card
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Data.Finset.Card
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Tactic.IntervalCases

namespace Cycbp

open SimpleGraph

universe u

variable {V : Type u}

@[simp] theorem proc_zero (k : ℕ) (G : SimpleGraph V) : proc k G 0 = G := rfl

theorem proc_succ (k : ℕ) (G : SimpleGraph V) (i : ℕ) :
    proc k G (i + 1) = step k (proc k G i) :=
  Function.iterate_succ_apply' _ _ _

theorem le_step (k : ℕ) (G : SimpleGraph V) : G ≤ step k G :=
  fun _ _ h => Or.inl h

theorem proc_mono (k : ℕ) (G : SimpleGraph V) : Monotone (proc k G) :=
  monotone_nat_of_le_succ fun i => by rw [proc_succ]; exact le_step k _

/-- Once the process repeats a graph it is constant from then on. -/
theorem proc_eq_of_stable {k : ℕ} {G : SimpleGraph V} {i : ℕ}
    (h : proc k G i = proc k G (i + 1)) : ∀ j, i ≤ j → proc k G j = proc k G i := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base => rfl
  | succ j _ ih => rw [proc_succ, ih, ← proc_succ, ← h]

/-- On a finite vertex set the process stabilises. -/
theorem exists_proc_stable [Finite V] (k : ℕ) (G : SimpleGraph V) :
    ∃ i, proc k G i = proc k G (i + 1) := by
  by_contra hne
  push Not at hne
  have hsm : StrictMono (proc k G) :=
    strictMono_nat_of_lt_succ fun i =>
      lt_of_le_of_ne (proc_mono k G (Nat.le_succ i)) (hne i)
  have : Finite (SimpleGraph V) := by
    classical
    have := Fintype.ofFinite V
    infer_instance
  exact not_injective_infinite_finite _ hsm.injective

theorem proc_runTime_stable [Finite V] (k : ℕ) (G : SimpleGraph V) :
    proc k G (runTime k G) = proc k G (runTime k G + 1) :=
  Nat.sInf_mem (exists_proc_stable k G)

/-- If `G_t ≠ G_{t+1}` then τ_k(G) > t. -/
theorem lt_runTime [Finite V] {k : ℕ} {G : SimpleGraph V} {t : ℕ}
    (h : proc k G t ≠ proc k G (t + 1)) : t < runTime k G := by
  by_contra hle
  push Not at hle
  exact h (by
    rw [proc_eq_of_stable (proc_runTime_stable k G) t hle,
      proc_eq_of_stable (proc_runTime_stable k G) (t + 1) (by omega)])

end Cycbp

namespace Cycbp

open SimpleGraph

universe u

variable {V : Type u} {G : SimpleGraph V}

theorem HasKPath.exists_isPathFn {k : ℕ} {x y : V} (h : HasKPath G k x y) :
    ∃ f : ℕ → V, IsPathFn G k f x y := by
  obtain ⟨p, hp, hl⟩ := h
  refine ⟨fun i => p.getVert i, ⟨by omega, p.getVert_zero, ?_, ?_, ?_⟩⟩
  · rw [show k - 1 = p.length by omega]
    exact p.getVert_length
  · intro i hi
    exact p.adj_getVert_succ (by omega)
  · intro i j hi hj e
    rw [p.getVert_eq_support_getElem (by omega), p.getVert_eq_support_getElem (by omega)] at e
    exact (hp.support_nodup.getElem_inj_iff).mp e

end Cycbp

namespace Cycbp

open SimpleGraph

universe u v

variable {V : Type u} {W : Type v}

theorem proc_map (f : V ↪ W) (G : SimpleGraph V) (k i : ℕ) :
    proc k (G.map f) i = (proc k G i).map f := by
  induction i with
  | zero => rfl
  | succ i ih => rw [proc_succ, proc_succ, ih, step_map]

theorem runTime_map (f : V ↪ W) (G : SimpleGraph V) (k : ℕ) :
    runTime k (G.map f) = runTime k G := by
  unfold runTime
  congr 1
  ext i
  simp only [Set.mem_ofPred_eq, proc_map, (SimpleGraph.map_injective f).eq_iff]

end Cycbp

namespace Cycbp

open SimpleGraph

universe u

variable {V : Type u}

/-- A pair absent at time `T` and present at time `t` forces `τ > T`. -/
theorem lt_runTime_of_adj {V : Type u} [Finite V] {k : ℕ} {G : SimpleGraph V} {a b : V} {T t : ℕ}
    (hT : ¬ (proc k G T).Adj a b) (ht : (proc k G t).Adj a b) : T < runTime k G := by
  apply lt_runTime
  intro hst
  rcases le_or_gt T t with h | h
  · exact hT (by rw [← proc_eq_of_stable hst t h]; exact ht)
  · exact hT (proc_mono k G h.le ht)

end Cycbp

namespace Cycbp

theorem pdMk_eq_iff {ℓ a b : ℕ} : pdMk ℓ a = pdMk ℓ b ↔ min a (ℓ + 2) = min b (ℓ + 2) := by
  constructor
  · intro h; exact congrArg Fin.val h
  · intro h; exact Fin.ext h

theorem pidx_pdMk {ℓ a : ℕ} (ha : a ≤ ℓ + 2) : pidx ℓ (pdMk ℓ a) = pdPi ℓ a := by
  unfold pidx pdPi pdMk
  simp only
  split_ifs <;> omega

theorem pd_adj_mk {ℓ a b : ℕ} (ha : a ≤ ℓ + 2) (hb : b ≤ ℓ + 2) (hne : a ≠ b)
    (h : pdPi ℓ a + 1 = pdPi ℓ b ∨ pdPi ℓ b + 1 = pdPi ℓ a ∨ (pdPi ℓ a = 0 ∧ pdPi ℓ b = 0)) :
    (PD ℓ).Adj (pdMk ℓ a) (pdMk ℓ b) := by
  refine ⟨?_, ?_⟩
  · intro e
    rw [pdMk_eq_iff] at e
    omega
  · rw [pidx_pdMk ha, pidx_pdMk hb]
    exact h

end Cycbp

namespace Cycbp

open SimpleGraph

universe u

theorem rE_four (n : ℕ) : rE n 4 = Nat.clog 3 (2 * n - 4) := by
  unfold rE
  norm_num
  rw [show 2 * n + 16 - 20 = 2 * n - 4 by omega]

end Cycbp

namespace Cycbp

open SimpleGraph

universe u

namespace Four

/-- In a connected non-bipartite graph, a pair absent at round `T` makes the running time `> T`. -/
theorem lt_runTime_of_absent {W : Type u} [Fintype W] (H : SimpleGraph W) (hconn : H.Connected)
    (hnb : ¬ H.Colorable 2) {a b : W} (hab : a ≠ b) {T : ℕ} (hT : ¬ (proc 4 H T).Adj a b) :
    T < runTime 4 H :=
  lt_runTime_of_adj hT (t := Nat.clog 3 (2 * Fintype.card W - 4))
    (by rw [nonbip_four_top H hconn hnb, top_adj]; exact hab)

theorem pdPi_lo {ℓ a : ℕ} (h : a ≤ ℓ) : pdPi ℓ a = a := by unfold pdPi; simp [h]

theorem pdPi_w0 (ℓ : ℕ) : pdPi ℓ (ℓ + 1) = 0 := by unfold pdPi; simp

theorem pdPi_wl (ℓ : ℕ) : pdPi ℓ (ℓ + 2) = ℓ := by unfold pdPi; simp

theorem pd_not_colorable {ℓ : ℕ} (hℓ : 1 ≤ ℓ) : ¬ (PD ℓ).Colorable 2 := by
  rintro ⟨c⟩
  have h01 : (PD ℓ).Adj (pdMk ℓ 0) (pdMk ℓ 1) :=
    pd_adj_mk (by omega) (by omega) (by omega) (by rw [pdPi_lo (by omega), pdPi_lo hℓ]; omega)
  have h12 : (PD ℓ).Adj (pdMk ℓ 1) (pdMk ℓ (ℓ + 1)) :=
    pd_adj_mk (by omega) (by omega) (by omega) (by rw [pdPi_lo hℓ, pdPi_w0]; omega)
  have h02 : (PD ℓ).Adj (pdMk ℓ 0) (pdMk ℓ (ℓ + 1)) :=
    pd_adj_mk (by omega) (by omega) (by omega) (by rw [pdPi_lo (by omega), pdPi_w0]; omega)
  have e1 : (c (pdMk ℓ 0)).val ≠ (c (pdMk ℓ 1)).val := fun e => c.valid h01 (Fin.ext e)
  have e2 : (c (pdMk ℓ 1)).val ≠ (c (pdMk ℓ (ℓ + 1))).val := fun e => c.valid h12 (Fin.ext e)
  have e3 : (c (pdMk ℓ 0)).val ≠ (c (pdMk ℓ (ℓ + 1))).val := fun e => c.valid h02 (Fin.ext e)
  have b1 := (c (pdMk ℓ 0)).isLt
  have b2 := (c (pdMk ℓ 1)).isLt
  have b3 := (c (pdMk ℓ (ℓ + 1))).isLt
  omega

theorem pd_connected {ℓ : ℕ} (hℓ : 1 ≤ ℓ) : (PD ℓ).Connected := by
  rw [connected_iff_exists_forall_reachable]
  refine ⟨pdMk ℓ 0, fun x => ?_⟩
  have hv : ∀ j, j ≤ ℓ → (PD ℓ).Reachable (pdMk ℓ 0) (pdMk ℓ j) := by
    intro j
    induction j with
    | zero => intro _; exact Reachable.refl _
    | succ j ih =>
      intro hj
      refine (ih (by omega)).trans (Adj.reachable ?_)
      exact pd_adj_mk (by omega) (by omega) (by omega)
        (by rw [pdPi_lo (by omega), pdPi_lo hj]; omega)
  have hx : x = pdMk ℓ x.val := Fin.ext (by simp [pdMk]; omega)
  rw [hx]
  rcases (by omega : x.val ≤ ℓ ∨ x.val = ℓ + 1 ∨ x.val = ℓ + 2) with h | h | h
  · exact hv _ h
  · rw [h]
    exact Adj.reachable (pd_adj_mk (by omega) (by omega) (by omega)
      (by rw [pdPi_lo (by omega), pdPi_w0]; omega))
  · rw [h]
    refine (hv (ℓ - 1) (by omega)).trans (Adj.reachable ?_)
    exact pd_adj_mk (by omega) (by omega) (by omega) (by rw [pdPi_lo (by omega), pdPi_wl]; omega)

/-- The triangle `0 1 2` with two leaves `3, 4` at `0`. -/
def tri2 : SimpleGraph (Fin 5) where
  Adj x y := x ≠ y ∧ (x.val = 0 ∨ y.val = 0 ∨ (x.val ≤ 2 ∧ y.val ≤ 2))
  symm := ⟨fun x y h => ⟨h.1.symm, by omega⟩⟩
  loopless := ⟨fun x h => h.1 rfl⟩

theorem tri2_adj {x y : Fin 5} :
    tri2.Adj x y ↔ x ≠ y ∧ (x.val = 0 ∨ y.val = 0 ∨ (x.val ≤ 2 ∧ y.val ≤ 2)) := Iff.rfl

theorem tri2_not_colorable : ¬ tri2.Colorable 2 := by
  rintro ⟨c⟩
  have h01 : tri2.Adj 0 1 := by rw [tri2_adj]; decide
  have h12 : tri2.Adj 1 2 := by rw [tri2_adj]; decide
  have h02 : tri2.Adj 0 2 := by rw [tri2_adj]; decide
  have e1 : (c 0).val ≠ (c 1).val := fun e => c.valid h01 (Fin.ext e)
  have e2 : (c 1).val ≠ (c 2).val := fun e => c.valid h12 (Fin.ext e)
  have e3 : (c 0).val ≠ (c 2).val := fun e => c.valid h02 (Fin.ext e)
  have b1 := (c 0).isLt
  have b2 := (c 1).isLt
  have b3 := (c 2).isLt
  omega

theorem tri2_connected : tri2.Connected := by
  rw [connected_iff_exists_forall_reachable]
  refine ⟨0, fun x => ?_⟩
  by_cases hx : x = 0
  · rw [hx]
  · exact Adj.reachable (by rw [tri2_adj]; exact ⟨Ne.symm hx, Or.inl rfl⟩)

theorem tri2_absent : ¬ (proc 4 tri2 1).Adj 3 4 := by
  rw [proc_succ, proc_zero]
  rintro (h | ⟨-, hp⟩)
  · rw [tri2_adj] at h
    revert h
    decide
  · obtain ⟨f, hf⟩ := hp.exists_isPathFn
    have h1 := hf.adj 0 (by omega)
    have h3 := hf.adj 2 (by omega)
    have hs := hf.stop
    rw [hf.start] at h1
    simp only [show 4 - 1 = 2 + 1 from rfl] at hs
    rw [hs] at h3
    rw [tri2_adj] at h1 h3
    have a1 : (f (0 + 1)).val = 0 := by
      rcases h1 with ⟨-, h | h | h⟩
      · exact absurd h (by decide)
      · exact h
      · exact absurd h.1 (by decide)
    have a2 : (f 2).val = 0 := by
      rcases h3 with ⟨-, h | h | h⟩
      · exact h
      · exact absurd h (by decide)
      · exact absurd h.2 (by decide)
    have := hf.inj 1 2 (by omega) (by omega) (Fin.ext (by rw [a2]; exact a1))
    omega

end Four

end Cycbp

open Cycbp
open SimpleGraph
universe u

/-- **Lower bound** (K4.2(c)): for `n ≥ 5` some graph on `n` labelled vertices has
`τ_4(G) ≥ rE n 4 = ⌈log₃(2n - 4)⌉`. -/
theorem solution (n : ℕ) (hn : 5 ≤ n) : ∃ G : SimpleGraph (Fin n), rE n 4 ≤ runTime 4 G := by
  rw [rE_four]
  set r := Nat.clog 3 (2 * n - 4) with hr
  have hr2 : 2 ≤ r := (Nat.lt_clog_iff_pow_lt (by norm_num)).mpr (by norm_num; omega)
  have hlow : 3 ^ (r - 1) < 2 * n - 4 := by
    have := Nat.pow_pred_clog_lt_self (b := 3) (x := 2 * n - 4) (by norm_num) (by omega)
    rwa [Nat.pred_eq_sub_one] at this
  rcases (by omega : r = 2 ∨ 3 ≤ r) with h2 | h3
  · -- `n = 5, 6`: the triangle with two leaves
    refine ⟨Four.tri2.map (Fin.castLEEmb hn), ?_⟩
    rw [runTime_map, h2]
    have := Four.lt_runTime_of_absent Four.tri2 Four.tri2_connected Four.tri2_not_colorable
      (by decide : (3 : Fin 5) ≠ 4) Four.tri2_absent
    omega
  · -- `n ≥ 7`: the path with a triangle
    have hP9 : 9 ≤ 3 ^ (r - 1) := by
      calc 9 = 3 ^ 2 := by norm_num
        _ ≤ 3 ^ (r - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hPo : 3 ^ (r - 1) % 2 = 1 := by rw [Nat.pow_mod]; norm_num
    set ℓ := (3 ^ (r - 1) - 1) / 2 with hℓ
    have hℓn : ℓ + 3 ≤ n := by omega
    refine ⟨(PD ℓ).map (Fin.castLEEmb hℓn), ?_⟩
    rw [runTime_map]
    have hA := pd_absent (k := 4) (ℓ := ℓ) (r := r) (by norm_num) ⟨2, rfl⟩ (by omega) hr2
      (by norm_num; omega)
    have := Four.lt_runTime_of_absent (PD ℓ) (Four.pd_connected (by omega))
      (Four.pd_not_colorable (by omega)) (a := pdV ℓ) (b := pdW ℓ)
      (fun e => by have := congrArg Fin.val e; simp [pdV, pdW] at this) hA
    omega
