-- Prove2me | solution 3 for Formalism.MainNotions.Gaps.EtaleWeightGaps.rhoK_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:44:00.879616+00:00
-- url     : https://prove2.me/submissions/612a5997-e141-497f-b74f-7be7e075abce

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
theorem solution (u : WeightFamilies.Wt D j) (a T : ℕ) (f : ↥(Vw X la N (addL u wL T))) :
    rhoK X la w u a T f = toWK X la w u a (toHK X la w u T f) := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold rhoK; try unfold toWK; try unfold toHK; first | rfl | simp_all | ring | omega | grind | aesop)
