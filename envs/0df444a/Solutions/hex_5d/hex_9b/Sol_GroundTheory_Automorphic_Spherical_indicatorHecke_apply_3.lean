-- Prove2me | solution 3 for GroundTheory.Automorphic.Spherical.indicatorHecke_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:57:52.805856+00:00
-- url     : https://prove2.me/submissions/e4cc6523-edc7-4670-9289-eae86531a56e

import Mathlib
import Definitions.hex_12.hex_e1.Def_GroundTheory_AutomorphicForms_SphericalMinuscule
import Definitions.hex_48.hex_d0.Def_GroundTheory_AutomorphicForms_SphericalIntegral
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
open MeasureTheory Matrix GLnLocal Iwasawa HeckeAlgebra AddMonoidAlgebra Polynomial
open ValuativeRel (valuation)
open scoped ValuativeRel Pointwise
open GroundTheory.Automorphic.Spherical
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
local notation "π" => (GLnLocal.uniformizer F : F)
variable [MeasurableSpace (GL (Fin n) F)] [BorelSpace (GL (Fin n) F)]
  {μ : Measure (GL (Fin n) F)} [μ.IsHaarMeasure]
theorem solution (U : Set (GL (Fin n) F)) (hc : IsCompact U) (ho : IsOpen U) (hU)
    (g : GL (Fin n) F) :
    (indicatorHecke μ U hc ho hU : HeckeAlgebra μ) g = U.indicator (fun _ => (1 : ℂ)) g := by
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
