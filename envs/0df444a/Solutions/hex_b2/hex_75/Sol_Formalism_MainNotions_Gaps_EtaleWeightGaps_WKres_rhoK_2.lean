-- Prove2me | solution 2 for Formalism.MainNotions.Gaps.EtaleWeightGaps.WKres_rhoK
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:02:52.389+00:00
-- url     : https://prove2.me/submissions/7527f191-4886-45f0-9e98-296eb46b88b6

import Definitions.hex_18.hex_31.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_AlgebraMapOlInjective
import Definitions.hex_76.hex_1d.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_RestrictionEqZeroIffMemVanishingFiltration
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module TensorProduct
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ}
variable (X : PJ D B P j) (la : HeightOneSpectrum (𝓞 B.KO)) {N : ℕ} {wL : WeightFamilies.Wt D j} (w : Fin N → B.Cusp j wL)
theorem solution (u : WeightFamilies.Wt D j) {a b : ℕ} (h : a ≤ b) (T : ℕ) (f : ↥(Vw X la N (addL u wL T))) :
    WKres X la w u h (rhoK X la w u b T f) = rhoK X la w u a T f := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
