-- Prove2me | solution 2 for GlobalTheory.FlagEmb.exists_coeff_of_mem_span_initial
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T21:15:27.905206+00:00
-- url     : https://prove2.me/submissions/1a51f23d-64bc-475f-b45a-984496115ae8

import Mathlib
import Definitions.hex_df.hex_62.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsFrameCover
import Definitions.hex_ec.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemSpanOfPluckerProportionalStatement
import Definitions.hex_c6.hex_df.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PreModelChartGluingStatement
import Definitions.hex_a0.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PreModelChartCompatible
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.LocM GlobalTheory.ShFam.Pad GlobalTheory.ProjSpace GlobalTheory.FlagEmb
open Formalism.MainNotions.DIV.Cons (intO)
open GlobalTheory GlobalTheory.FlagEmb
theorem _root_.solution {k V : Type} [Field k] [AddCommGroup V] [Module k V] {m n : ℕ} (h : n ≤ m)
    (c : Fin m → V) {v : V} (hv : v ∈ Submodule.span k (Set.range fun l : Fin n => c (Fin.castLE h l))) :
    ∃ cf : Fin m → k, (∀ j : Fin m, n ≤ (j : ℕ) → cf j = 0) ∧ v = ∑ j, cf j • c j := by
  classical
  obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun k).1 hv
  refine ⟨fun j => if hj : (j : ℕ) < n then a ⟨j, hj⟩ else 0, fun j hj => by simp [not_lt.2 hj], ?_⟩
  refine (Fintype.sum_of_injective (Fin.castLE h) (Fin.castLE_injective h)
    (fun l : Fin n => a l • c (Fin.castLE h l))
    (fun j : Fin m => (if hj : (j : ℕ) < n then a ⟨j, hj⟩ else 0) • c j) ?_ ?_)
  · intro j hj
    have : ¬ (j : ℕ) < n := by
      intro hlt
      exact hj ⟨⟨j, hlt⟩, Fin.ext rfl⟩
    simp [this]
  · intro l
    simp [l.2]
