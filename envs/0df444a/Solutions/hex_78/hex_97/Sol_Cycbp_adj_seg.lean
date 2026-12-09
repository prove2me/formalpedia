-- Prove2me | solution 1 for Cycbp.adj_seg
-- status  : ACCEPTED   (prove)
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T07:47:59.332041+00:00
-- url     : https://prove2.me/submissions/050be193-f479-4e8b-ad64-ac59ff243c21

import Definitions.hex_fc.hex_47.Def_Cycbp_Far
import Theorems.hex_84.hex_d9.Thm_Cycbp_IsPathFn_hasKPath
import Theorems.hex_69.hex_e3.Thm_Cycbp_step_map
import Theorems.hex_55.hex_20.Thm_Cycbp_PP_adj_of_inSig_even

namespace Cycbp

open SimpleGraph

universe u

variable {V : Type u}

theorem proc_succ (k : ℕ) (G : SimpleGraph V) (i : ℕ) :
    proc k G (i + 1) = step k (proc k G i) :=
  Function.iterate_succ_apply' _ _ _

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

/-- Monotonicity: a path in `G` is a path in any `H ≥ G`. -/
theorem IsPathFn.mono {H : SimpleGraph V} (hGH : G ≤ H) {k : ℕ} {f : ℕ → V} {x y : V}
    (h : IsPathFn G k f x y) : IsPathFn H k f x y :=
  ⟨h.pos, h.start, h.stop, fun i hi => hGH (h.adj i hi), h.inj⟩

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

end Cycbp

namespace Cycbp

set_option linter.unusedSimpArgs false

open SimpleGraph

universe u

section Mono

variable {V : Type u}

theorem step_le_step {k : ℕ} {G H : SimpleGraph V} (h : G ≤ H) : step k G ≤ step k H := by
  intro x y hxy
  rcases hxy with hG | ⟨hne, hp⟩
  · exact Or.inl (h hG)
  · obtain ⟨f, hf⟩ := hp.exists_isPathFn
    exact Or.inr ⟨hne, (hf.mono h).hasKPath⟩

/-- **(Mono).** `G ≤ H` implies `G_i ≤ H_i` for every `i`. -/
theorem proc_le_proc {k : ℕ} {G H : SimpleGraph V} (h : G ≤ H) (i : ℕ) : proc k G i ≤ proc k H i := by
  induction i with
  | zero => exact h
  | succ i ih => rw [proc_succ, proc_succ]; exact step_le_step ih

end Mono

namespace Blk

end Blk

end Cycbp

open Cycbp
universe u

theorem solution {V : Type u} {G : SimpleGraph V} {k : ℕ} (hk : 4 ≤ k) (heven : Even k) {m : ℕ}
    (hm : 2 * (k - 1) ≤ m) {u : ℕ → V} {p0 : ℕ}
    (hadj : ∀ t, t + 1 < m → G.Adj (u (p0 + t)) (u (p0 + t + 1)))
    (hinj : ∀ s t, s < m → t < m → u (p0 + s) = u (p0 + t) → s = t)
    {a a' i : ℕ} (ha : p0 ≤ a) (haa : a < a') (ha' : a' < p0 + m) (hi : 1 ≤ i)
    (hX : InSig k (((k : ℤ) - 1) ^ i - ((a' : ℤ) - a))) :
    (proc k G i).Adj (u a) (u a') := by
  let φf : Fin m → V := fun j => u (p0 + j.val)
  have hφ : Function.Injective φf := fun x y e => Fin.ext (hinj _ _ x.2 y.2 e)
  let φ : Fin m ↪ V := ⟨φf, hφ⟩
  have hle : (SimpleGraph.pathGraph m).map φ ≤ G := by
    intro x y hxy
    rw [SimpleGraph.map_adj] at hxy
    obtain ⟨x, y, hij, rfl, rfl⟩ := hxy
    rw [SimpleGraph.pathGraph_adj] at hij
    change G.Adj (u (p0 + x.val)) (u (p0 + y.val))
    rcases hij with h | h
    · have := hadj x.val (by omega); rwa [add_assoc, h] at this
    · have := hadj y.val (by omega); rw [add_assoc, h] at this; exact this.symm
  let x : Fin m := ⟨a - p0, by omega⟩
  let y : Fin m := ⟨a' - p0, by omega⟩
  have hxy : x.val < y.val := by simp only [x, y]; omega
  have hX' : InSig k (((k : ℤ) - 1) ^ i - ((y.val : ℤ) - x.val)) := by
    have e : ((y.val : ℤ) - x.val) = (a' : ℤ) - a := by
      simp only [x, y]; push_cast [ha, (by omega : p0 ≤ a')]; ring
    rwa [e]
  have hP := PP_adj_of_inSig_even hk heven hm hi hxy hX'
  have h1 := proc_le_proc (k := k) hle i
  rw [proc_map] at h1
  have h2 := h1 ((SimpleGraph.map_adj φ _ _ _).mpr ⟨_, _, hP, rfl, rfl⟩)
  change (proc k G i).Adj (u (p0 + (a - p0))) (u (p0 + (a' - p0))) at h2
  rwa [show p0 + (a - p0) = a by omega, show p0 + (a' - p0) = a' by omega] at h2
