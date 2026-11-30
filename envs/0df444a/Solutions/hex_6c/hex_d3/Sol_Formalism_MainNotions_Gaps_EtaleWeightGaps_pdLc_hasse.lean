-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.EtaleWeightGaps.pdLc_hasse
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:14:35.333199+00:00
-- url     : https://prove2.me/submissions/4fa6dc5e-11bb-4354-bf7b-72194b840c45

import Definitions.hex_18.hex_31.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_AlgebraMapOlInjective
import Definitions.hex_49.hex_ee.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_HasseKpAlgebraMapKl

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module TensorProduct
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ}
open Finset.HasAntidiagonal
variable (X : PJ D B P j) (la : HeightOneSpectrum (𝓞 B.KO)) {N : ℕ} {wL : WeightFamilies.Wt D j} (w : Fin N → B.Cusp j wL)
namespace Formalism.MainNotions.Gaps.EtaleWeightGaps
theorem _root_.solution (p : Idx D j N) (β : Idx D j N →₀ ℕ) (x : Lc X la w) :
    pdLc X la w p (hasse X la w β x) = (β p + 1) • hasse X la w (β + Finsupp.single p 1) x := Tay.dv_co (tayLc_iterAt X la w) p β x
end Formalism.MainNotions.Gaps.EtaleWeightGaps
