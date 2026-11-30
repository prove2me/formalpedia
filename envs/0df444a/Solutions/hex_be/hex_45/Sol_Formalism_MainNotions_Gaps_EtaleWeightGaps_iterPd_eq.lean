-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.EtaleWeightGaps.iterPd_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:14:19.176777+00:00
-- url     : https://prove2.me/submissions/cdcb50e6-6b4d-439c-a28f-f380362d780d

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
theorem _root_.solution (β : Idx D j N →₀ ℕ) : iterPd X la w β =
    Finset.univ.noncommProd (fun p => ((pdLc X la w p : Lc X la w →ₗ[X.Kl la] Lc X la w) :
      Module.End (X.Kl la) (Lc X la w)) ^ β p)
      (fun p _ q _ _ => Commute.pow_pow (LinearMap.ext fun x => pdLc_comm X la w p q x) _ _) := rfl
end Formalism.MainNotions.Gaps.EtaleWeightGaps
