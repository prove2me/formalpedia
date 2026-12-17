-- Prove2me | solution 2 for GlobalTheory.FlagAmple.PlkVal.prod_castLE
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-17T00:29:20.474308+00:00
-- url     : https://prove2.me/submissions/85832d54-bc05-4d00-aad3-5072016e406f

import Mathlib
import Definitions.hex_e7.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemNonzeroLocusSecOfRat
import Definitions.hex_07.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PluckerNonzeroIffIndependent
import Definitions.hex_36.hex_22.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsCoordNeZero
import Definitions.hex_59.hex_01.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_DualGramInterpGram
import Definitions.hex_23.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverCompOfIsClosedImmersion
import Definitions.hex_df.hex_62.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsFrameCover
import Definitions.hex_fa.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PluckerRegularImpliesGeneration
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
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FlagAmple GlobalTheory.FlagAmple.PlkVal
open GlobalTheory.FlagAmple.PlkLoc GlobalTheory.ProjSpace GlobalTheory.Cartier GlobalTheory.Cartier.CartierDiv GlobalTheory.FlagBundle GlobalTheory.FlagEmb GlobalTheory.QCoh.Qcqs
theorem _root_.solution {M : Type} [CommMonoid M] {n i : ℕ} (h : i ≤ n) (f : Fin n → M) :
    ∏ a : Fin i, f (Fin.castLE h a) = ∏ a : Fin n, if (a : ℕ) < i then f a else 1 := by
  symm
  rw [show ∏ j : Fin i, f (Fin.castLE h j) = ∏ j ∈ Finset.univ.map (Fin.castLEEmb h),
      (if (j : ℕ) < i then f j else 1) from by
    rw [Finset.prod_map]; exact Finset.prod_congr rfl fun j _ => by simp [j.isLt]]
  exact (Finset.prod_subset (Finset.subset_univ _) (fun a _ ha => by
    rw [if_neg]; intro hlt
    exact ha (Finset.mem_map.mpr ⟨⟨a, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩))).symm
