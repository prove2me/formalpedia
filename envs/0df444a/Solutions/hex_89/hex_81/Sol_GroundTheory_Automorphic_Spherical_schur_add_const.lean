-- Prove2me | solution 1 for GroundTheory.Automorphic.Spherical.schur_add_const
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-30T15:52:12.524957+00:00
-- url     : https://prove2.me/submissions/e2b12107-b003-418c-986a-e3e8c5fc98b3

import Mathlib
import Definitions.hex_4d.hex_0d.Def_GroundTheory_AutomorphicForms_MacdonaldWhittaker
import Definitions.hex_af.hex_10.Def_GroundTheory_AutomorphicForms_MacdonaldWhittakerHecke
import Theorems.hex_e3.hex_06.Thm_GroundTheory_Automorphic_Spherical_altQuot_mul_of_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.Spherical
open MeasureTheory Matrix GLnLocal Iwasawa HeckeAlgebra AddMonoidAlgebra Finset
open scoped ValuativeRel Pointwise
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
local notation "π" => (GLnLocal.uniformizer F : F)
variable [MeasurableSpace (GL (Fin n) F)] [BorelSpace (GL (Fin n) F)]
  {μ : Measure (GL (Fin n) F)} [μ.IsHaarMeasure]
namespace GroundTheory.Automorphic.Spherical
theorem _root_.solution (l : Fin n → ℤ) (c : ℤ) :
    schur (l + fun _ => c) = monomial (fun _ : Fin n => c) * schur l := by
  rw [schur, schur, show l + (fun _ => c) + staircase n = (fun _ => c) + (l + staircase n) by abel,
    monomial_add, altQuot_mul_of_symm (permAct_monomial_const c)]
end GroundTheory.Automorphic.Spherical
