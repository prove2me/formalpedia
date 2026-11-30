-- Prove2me | solution 1 for GroundTheory.Automorphic.FourierWhittaker.partialCoeff_zero_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T23:13:22.751453+00:00
-- url     : https://prove2.me/submissions/f7388d4a-68e7-4c7e-bc92-c1a3f718972d

import Mathlib
import Definitions.hex_60.hex_cd.Def_GroundTheory_AutomorphicForms_FourierWhittaker_IsAddFundamentalDomainImageOfMapVecLattice
import Definitions.hex_13.hex_f1.Def_GroundTheory_AutomorphicForms_FourierWhittaker_Series
import Definitions.hex_aa.hex_ff.Def_GroundTheory_AutomorphicForms_FourierWhittaker_AlgebraMapIntegerMemIntegralFiniteAdeles
import Definitions.hex_da.hex_0b.Def_GroundTheory_AutomorphicForms_FourierWhittaker_AdelicCharPairTorusPtSingle
import Definitions.hex_3e.hex_47.Def_GroundTheory_AutomorphicForms_FourierWhittaker_UMatColXEqFromBlocks
import Definitions.hex_f0.hex_f4.Def_GroundTheory_AutomorphicForms_FourierWhittaker_PartialCoeffDiagonalBlockGLEqVecCoeff
import Definitions.hex_07.hex_52.Def_GroundTheory_AutomorphicForms_FourierWhittaker_Smooth
import Definitions.hex_f3.hex_0c.Def_GroundTheory_AutomorphicForms_FourierWhittaker_PartialCoeffBlockGLEqOfVecMulEq
import Definitions.hex_a8.hex_ff.Def_GroundTheory_AutomorphicForms_FourierWhittaker_Single
import Definitions.hex_de.hex_b6.Def_GroundTheory_AutomorphicForms_FourierWhittaker_IsAddFundamentalDomainShearSymm
import Definitions.hex_c6.hex_18.Def_GroundTheory_AutomorphicForms_FourierWhittaker
import Theorems.hex_df.hex_35.Thm_GroundTheory_Automorphic_FourierWhittaker_stepCoeff_zero
import Theorems.hex_b8.hex_8a.Thm_GroundTheory_Automorphic_FourierWhittaker_partialCoeff_of_lt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField NumberField.mixedEmbedding MeasureTheory Topology Set Filter IsDedekindDomain Matrix
open scoped NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.FourierWhittaker
open AutomorphicForm
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
namespace GroundTheory.Automorphic.FourierWhittaker
theorem _root_.solution (ϕ : AdelicGLn.AdelicGL K n → ℂ) (hn : 0 < n) :
    partialCoeff ϕ 0 = partialCoeff ϕ 1 := by
  funext g
  rw [partialCoeff_of_lt ϕ hn, stepCoeff_zero]
end GroundTheory.Automorphic.FourierWhittaker
