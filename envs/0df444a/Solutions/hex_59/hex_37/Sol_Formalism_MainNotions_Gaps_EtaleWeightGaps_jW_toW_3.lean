-- Prove2me | solution 3 for Formalism.MainNotions.Gaps.EtaleWeightGaps.jW_toW
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:47:10.471709+00:00
-- url     : https://prove2.me/submissions/21542d56-fb76-48d2-8fc0-5bbf07cec5dc

import Definitions.hex_d5.hex_2a.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_SectionMonomialGenerators
import Definitions.hex_8b.hex_27.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_IntegralFormsEqSpan
import Theorems.hex_08.hex_a1.Thm_Formalism_MainNotions_Gaps_T0_LocDat_InTie_toW
import Theorems.hex_b2.hex_3c.Thm_Formalism_MainNotions_Gaps_T0_LocDat_Ok_toW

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
variable (X : PJ D B P j) (la : HeightOneSpectrum (𝓞 B.KO)) (N : ℕ) (ka : WeightFamilies.Wt D j)
theorem solution (F : B.Mlat j ka) : jW X la N ka (toW X la ka F) = embV X la N ka F := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold toW; try unfold embV; first | rfl | ring | abel | norm_num | simp_all | grind)
