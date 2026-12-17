-- Prove2me | solution 2 for GlobalTheory.FlagAmple.PlkVal.sum_castLE
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-17T00:34:03.489029+00:00
-- url     : https://prove2.me/submissions/98583531-200a-446d-9e04-27ab7d72f7a6

import Mathlib
import Definitions.hex_e7.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemNonzeroLocusSecOfRat
import Definitions.hex_07.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PluckerNonzeroIffIndependent
import Definitions.hex_36.hex_22.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsCoordNeZero
import Definitions.hex_59.hex_01.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_DualGramInterpGram
import Definitions.hex_23.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverCompOfIsClosedImmersion
import Definitions.hex_df.hex_62.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsFrameCover
import Definitions.hex_fa.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PluckerRegularImpliesGeneration
import Theorems.hex_dc.hex_ff.Thm_Formalism_L2_Pj_sum_castLE
import Theorems.hex_db.hex_34.Thm_ReciprocityTheory_AnForm_P_sum_castLE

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
theorem _root_.solution {M : Type} [AddCommMonoid M] {n i : ℕ} (h : i ≤ n) (f : Fin n → M)
    (hf : ∀ a : Fin n, i ≤ (a : ℕ) → f a = 0) : ∑ a : Fin n, f a = ∑ a : Fin i, f (Fin.castLE h a) := by
  rw [show ∑ a : Fin i, f (Fin.castLE h a) = ∑ a ∈ Finset.univ.map (Fin.castLEEmb h), f a from by
    rw [Finset.sum_map]; first | rfl | simp]
  exact (Finset.sum_subset (Finset.subset_univ _) (fun a _ ha => hf a (by
    by_contra hlt; push_neg at hlt
    exact ha (Finset.mem_map.mpr ⟨⟨a, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)))).symm
