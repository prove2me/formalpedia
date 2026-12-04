-- Prove2me | solution 1 for GlobalTheory.SkewMove.mem_of_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T13:56:44.747029+00:00
-- url     : https://prove2.me/submissions/84d9971b-f0c6-4a17-9b25-d5ff25711136

import Mathlib
import Definitions.hex_3f.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetVecEq
import Definitions.hex_67.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_WeilOperatorRationalTranslateMemThetaFunctions
import Definitions.hex_d3.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIdeleGenerator
import Definitions.hex_20.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsHalfIdem
import Definitions.hex_53.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSplitSupportedUnitaryMovingToSelfDualSkewL
import Theorems.hex_5e.hex_00.Thm_Formalism_L2_DIV_LiftTest_mem_one_iff
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_84.hex_4f.Thm_GlobalTheory_HeckeVal_inc_mem_iff
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_c0.hex_af.Thm_GlobalTheory_NormSum_MovedTheta_inc_int
import Theorems.hex_ea.hex_a7.Thm_GlobalTheory_NormSum_VacMove_inc_int
import Theorems.hex_93.hex_84.Thm_GlobalTheory_TauLat_mem_one_iff
import Theorems.hex_e1.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_mul_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Pointwise
open Formalism.BasicNotions Formalism.IndefR.Links IsDedekindDomain NumberField
open Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3
open Formalism.L2.Host (HChar)
open GlobalTheory.ChiGrid GlobalTheory.LeafRestExamples GlobalTheory.FunObj.SqNum GlobalTheory.NormSum GlobalTheory.FunObj.StdDatum
open GlobalTheory.Mem.Col2.SplitChar (finIdl)
noncomputable section
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.SkewMove
variable {D : D7}
namespace GlobalTheory.SkewMove
theorem _root_.solution {𝔪 : Ideal (𝓞 D.host.E)} (h𝔪 : 𝔪 ≠ ⊥) {y : (AE D)ˣ} {k : ℕ} {b : Fin k → 𝓞 D.host.E}
    {w : Fin k → AE D} (hb : ∀ i, b i ∈ 𝔪) (hw : ∀ i, w i ∈ OhE D) (hy : (y : AE D) = ∑ i, inc D (b i : D.host.E) * w i)
    {z : D.host.E} (hz : ((y⁻¹ : (AE D)ˣ) : AE D) * inc D z ∈ OhE D) :
    z ∈ ((𝔪 : FractionalIdeal (𝓞 D.host.E)⁰ D.host.E)) := by
  have h0 : ((𝔪 : FractionalIdeal (𝓞 D.host.E)⁰ D.host.E)) ≠ 0 := by
    rwa [Ne, FractionalIdeal.coeIdeal_eq_zero]
  rw [← inv_inv ((𝔪 : FractionalIdeal (𝓞 D.host.E)⁰ D.host.E)), FractionalIdeal.mem_inv_iff (inv_ne_zero h0)]
  intro β hβ
  rw [FractionalIdeal.mem_inv_iff h0] at hβ
  have hint : ∀ i, inc D ((b i : D.host.E) * β) ∈ OhE D := fun i => by
    have h := hβ _ (FractionalIdeal.mem_coeIdeal_of_mem _ (hb i))
    rw [mul_comm] at h
    obtain ⟨r, hr⟩ := (FractionalIdeal.mem_one_iff _).1 h
    rw [← hr]; exact VacMove.inc_int D r
  have e : inc D (z * β) = (((y⁻¹ : (AE D)ˣ) : AE D) * inc D z) * ∑ i, inc D ((b i : D.host.E) * β) * w i := by
    have : ∑ i, inc D ((b i : D.host.E) * β) * w i = (y : AE D) * inc D β := by
      rw [hy, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by rw [map_mul]; ring
    rw [this, map_mul]
    linear_combination (-(inc D z * inc D β)) * y.inv_mul
  have hm : inc D (z * β) ∈ OhE D := e ▸ mul_mem hz (sum_mem fun i _ => mul_mem (hint i) (hw i))
  rw [GlobalTheory.HeckeVal.inc_mem_iff] at hm
  rw [FractionalIdeal.mem_one_iff]
  exact ⟨⟨_, hm⟩, rfl⟩
end GlobalTheory.SkewMove
