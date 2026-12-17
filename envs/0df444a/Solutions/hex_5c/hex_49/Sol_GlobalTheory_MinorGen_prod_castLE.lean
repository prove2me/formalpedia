-- Prove2me | solution 1 for GlobalTheory.MinorGen.prod_castLE
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-17T00:29:06.045098+00:00
-- url     : https://prove2.me/submissions/8c3810ff-c8af-47b9-923d-3ebccd5cc034

import Mathlib
import Definitions.hex_e7.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemNonzeroLocusSecOfRat
import Definitions.hex_07.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PluckerNonzeroIffIndependent
import Definitions.hex_fe.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PluckerFunctionGeneratesAtPoint
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.ShFam GlobalTheory.ShFam.Pad
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
noncomputable section
open GlobalTheory GlobalTheory.MinorGen
theorem _root_.solution {M : Type*} [CommMonoid M] {n i : ℕ} (h : i ≤ n) (F : Fin n → M) :
    ∏ b : Fin n, (if (b : ℕ) < i then F b else 1) = ∏ j : Fin i, F (Fin.castLE h j) := by
  rw [show ∏ j : Fin i, F (Fin.castLE h j) = ∏ j ∈ Finset.univ.map (Fin.castLEEmb h),
      (if (j : ℕ) < i then F j else 1) from by
    rw [Finset.prod_map]; exact Finset.prod_congr rfl fun j _ => by simp [j.isLt]]
  exact (Finset.prod_subset (Finset.subset_univ _) (fun a _ ha => by
    rw [if_neg]; intro hlt
    exact ha (Finset.mem_map.mpr ⟨⟨a, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩))).symm
