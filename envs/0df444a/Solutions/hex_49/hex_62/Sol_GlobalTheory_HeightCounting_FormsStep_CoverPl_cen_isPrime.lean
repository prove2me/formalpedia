-- Prove2me | solution 1 for GlobalTheory.HeightCounting.FormsStep.CoverPl.cen_isPrime
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T06:46:30.477416+00:00
-- url     : https://prove2.me/submissions/81e71415-eb44-4377-a2d8-571503864329

import Definitions.hex_92.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExponentAndTwistData
import Definitions.hex_7d.hex_95.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTwistIndexOfCoefficientFieldPlace
import Theorems.hex_f3.hex_71.Thm_GlobalTheory_HeightCounting_FormsStep_CoverPl_mem_cen

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting GlobalTheory.HeightCounting.FormsStep NumberField IsDedekindDomain Polynomial
open scoped TensorProduct
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX
  GlobalTheory.HeightCounting GlobalTheory.HeightCounting.FormsStep NumberField IsDedekindDomain Polynomial
open GlobalTheory GlobalTheory.HeightCounting GlobalTheory.HeightCounting.FormsStep GlobalTheory.HeightCounting.FormsStep.CoverPl
variable {K : Type} [Field K] [NumberField K]
namespace GlobalTheory.HeightCounting.FormsStep.CoverPl
theorem _root_.solution (v : AddValuation K (WithTop ℤ)) : (cen v).IsPrime where
  ne_top' h := by
    have h1 : (1 : 𝓞 K) ∈ cen v := h ▸ Submodule.mem_top
    change 0 < v (1 : K) at h1
    rw [v.map_one] at h1
    exact lt_irrefl _ h1
  mem_or_mem' {a b} hab := by
    by_contra hn
    push_neg at hn
    have ha : v (a : K) = 0 := le_antisymm (not_lt.mp (fun h => hn.1 h)) (v_nonneg_int v a)
    have hb : v (b : K) = 0 := le_antisymm (not_lt.mp (fun h => hn.2 h)) (v_nonneg_int v b)
    have h := (mem_cen (v := v)).mp hab
    change 0 < v ((a : K) * (b : K)) at h
    rw [v.map_mul, ha, hb, add_zero] at h
    exact lt_irrefl _ h
end GlobalTheory.HeightCounting.FormsStep.CoverPl
