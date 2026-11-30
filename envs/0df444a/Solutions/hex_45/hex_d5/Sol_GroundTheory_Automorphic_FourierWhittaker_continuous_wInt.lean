-- Prove2me | solution 1 for GroundTheory.Automorphic.FourierWhittaker.continuous_wInt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T23:13:35.922617+00:00
-- url     : https://prove2.me/submissions/352ba9c1-a708-4f33-9eff-492880e9ff46

import Mathlib
import Definitions.hex_f3.hex_0c.Def_GroundTheory_AutomorphicForms_FourierWhittaker_PartialCoeffBlockGLEqOfVecMulEq
import Definitions.hex_a8.hex_ff.Def_GroundTheory_AutomorphicForms_FourierWhittaker_Single
import Theorems.hex_fa.hex_76.Thm_GroundTheory_Automorphic_FourierWhittaker_continuous_supSum
import Theorems.hex_25.hex_28.Thm_GroundTheory_Automorphic_FourierWhittaker_continuous_uGL
import Theorems.hex_43.hex_54.Thm_GroundTheory_Automorphic_Reduction_IsUnitriangular_mul
import Theorems.hex_a6.hex_df.Thm_GroundTheory_Global_continuous_adelicChar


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
variable {K : Type*} [Field K] [NumberField K]
variable {n : ℕ}
namespace GroundTheory.Automorphic.FourierWhittaker
theorem _root_.solution (m : ℕ) {ϕ : AdelicGLn.AdelicGL K n → ℂ} (hϕ : Continuous ϕ)
    (g : AdelicGLn.AdelicGL K n) : Continuous (wInt m ϕ g) :=
  (hϕ.comp (continuous_uGL.mul continuous_const)).mul
    (continuous_subtype_val.comp (GroundTheory.Global.continuous_adelicChar.comp (continuous_supSum m).neg))
end GroundTheory.Automorphic.FourierWhittaker
