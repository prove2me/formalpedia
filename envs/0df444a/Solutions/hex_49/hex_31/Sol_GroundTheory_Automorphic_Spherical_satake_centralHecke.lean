-- Prove2me | solution 1 for GroundTheory.Automorphic.Spherical.satake_centralHecke
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-30T15:24:50.186727+00:00
-- url     : https://prove2.me/submissions/7052f26b-9945-453b-852a-a2059d67e523

import Mathlib
import Definitions.hex_12.hex_e1.Def_GroundTheory_AutomorphicForms_SphericalMinuscule
import Definitions.hex_48.hex_d0.Def_GroundTheory_AutomorphicForms_SphericalIntegral
import Theorems.hex_46.hex_4c.Thm_GroundTheory_Automorphic_Spherical_centralHecke_apply
import Theorems.hex_38.hex_93.Thm_GroundTheory_Automorphic_Iwasawa_iwasawaExponent_torusPow
import Theorems.hex_5b.hex_ae.Thm_GroundTheory_Automorphic_Spherical_apply_out
import Theorems.hex_e0.hex_75.Thm_GroundTheory_Automorphic_Spherical_iwasawaExponent_out
import Theorems.hex_91.hex_ed.Thm_GroundTheory_Automorphic_Spherical_satake_eq_sum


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
namespace GroundTheory.Automorphic.Spherical
theorem _root_.solution :
    satake μ (centralHecke μ (F := F) (n := n)) =
      (μ.real (integralGL F n : Set (GL (Fin n) F)) : ℂ) • monomial (fun _ => -1) := by
  classical
  set z := torusPow F n (fun _ => (-1 : ℤ))
  have hz : z ∈ centralSet F n := mem_centralSet.2 (by rw [inv_mul_cancel]; exact one_mem _)
  rw [satake_eq_sum _ {(QuotientGroup.mk z : GL (Fin n) F ⧸ integralGL F n)}]
  · rw [Finset.sum_singleton, iwasawaExponent_out, iwasawaExponent_torusPow, apply_out,
      centralHecke_apply, Set.indicator_of_mem hz]
  · intro x hx
    rw [centralHecke_apply]
    refine Set.indicator_of_notMem (fun hm => hx ?_) _
    rw [Finset.mem_singleton, ← QuotientGroup.out_eq' x]
    exact (QuotientGroup.eq.2 (mem_centralSet.1 hm)).symm
end GroundTheory.Automorphic.Spherical
