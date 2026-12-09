-- Prove2me | solution 1 for Cycbp.topath
-- status  : ACCEPTED   (prove)
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T07:33:02.46128+00:00
-- url     : https://prove2.me/submissions/dcf8860e-e55f-4e68-82bb-2700f67dab32

import Definitions.hex_fc.hex_47.Def_Cycbp_Far
import Theorems.hex_84.hex_d9.Thm_Cycbp_IsPathFn_hasKPath
import Theorems.hex_69.hex_e3.Thm_Cycbp_step_map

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
open SimpleGraph
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
universe u
variable {V : Type u} {k : ℕ}

/-- **Lemma "topath".** If `x`, `y` are the ends of a path of `G` on `m` vertices and the ends of `P_m`
are adjacent in `P_m^t`, then `xy` is an edge of `G_t` (by (Mono)). -/
theorem solution {G : SimpleGraph V} {m t : ℕ} {f : ℕ → V} {x y : V} (hf : IsPathFn G m f x y)
    (h : (PP k m t).Adj ⟨0, hf.pos⟩ ⟨m - 1, by have := hf.pos; omega⟩) : (proc k G t).Adj x y := by
  let φf : Fin m → V := fun i => f i.val
  have hφ : Function.Injective φf := fun i j e => Fin.ext (hf.inj _ _ i.2 j.2 e)
  let φ : Fin m ↪ V := ⟨φf, hφ⟩
  have hle : (pathGraph m).map φ ≤ G := by
    intro a b hab
    rw [SimpleGraph.map_adj] at hab
    obtain ⟨i, j, hij, rfl, rfl⟩ := hab
    rw [pathGraph_adj] at hij
    change G.Adj (f i.val) (f j.val)
    rcases hij with h | h
    · have := hf.adj i.val (by omega); rwa [h] at this
    · have := hf.adj j.val (by omega); rw [h] at this; exact this.symm
  have h1 := proc_le_proc (k := k) hle t
  rw [proc_map] at h1
  have h2 := h1 ((SimpleGraph.map_adj φ _ _ _).mpr ⟨_, _, h, rfl, rfl⟩)
  change (proc k G t).Adj (f 0) (f (m - 1)) at h2
  rwa [hf.start, hf.stop] at h2
