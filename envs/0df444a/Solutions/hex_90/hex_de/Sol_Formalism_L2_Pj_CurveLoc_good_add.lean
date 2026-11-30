-- Prove2me | solution 1 for Formalism.L2.Pj.CurveLoc.good_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T21:43:22.8346+00:00
-- url     : https://prove2.me/submissions/f13fe870-25d9-4032-b5d7-3acf4d187904

import Definitions.hex_7e.hex_c8.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveComp
import Definitions.hex_5a.hex_14.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveCountA
import Definitions.hex_6a.hex_23.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveLoc
import Theorems.hex_13.hex_67.Thm_Formalism_L2_Pj_CurveLoc_den_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.Gaps.EtaleWeightGaps ReciprocityTheory.ChartRestriction.G.Geo.Tor TensorProduct
open Formalism.L2.Pj.CurveLoc
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ} (X : PJ D B P j) (la : HeightOneSpectrum (𝓞 B.KO))
  (N : ℕ) {wL : WeightFamilies.Wt D j} (w : Fin N → B.Cusp j wL)
variable {Ω : Type} [Field Ω] [Algebra B.KO Ω] (gF : X.Forms →ₐ[B.KO] Ω)
namespace Formalism.L2.Pj.CurveLoc
theorem _root_.solution {r s : RZs X la N Ω gF w} (hr : Good X la N w gF r) (hs : Good X la N w gF s) :
    Good X la N w gF (r + s) := by
  obtain ⟨a, p, hp, he⟩ := hr
  obtain ⟨a', p', hp', he'⟩ := hs
  refine ⟨p' * a + p * a', p * p', den_mul X la N w gF hp hp', ?_⟩
  rw [map_mul, map_add, map_mul, map_mul, ← he, ← he']
  ring
end Formalism.L2.Pj.CurveLoc
