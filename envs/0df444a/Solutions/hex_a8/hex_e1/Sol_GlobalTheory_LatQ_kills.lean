-- Prove2me | solution 1 for GlobalTheory.LatQ.kills
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T16:46:30.093056+00:00
-- url     : https://prove2.me/submissions/ff5729de-1fa3-4c17-8660-d0f42a9828ad

import Mathlib
import Definitions.hex_37.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetIPSmulRight
import Definitions.hex_8a.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RepL
import Definitions.hex_c4.hex_0f.Def_CompanionTheory_EightfoldTheory_VariationTheory_AutomorphicForms_Newform
import Definitions.hex_5e.hex_da.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoeffEisensteinSeriesTwistedQExpansionDoubleStatement
import Definitions.hex_4e.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SummableRegularizedEisensteinLatticeTermStatement
import Definitions.hex_ad.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LipschitzWeightOnePeriodicMeanZeroStatement
import Definitions.hex_b3.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LipschitzFormulaPeriodicWeightStatement
import Definitions.hex_23.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TendstoAtTopOfCofinite
import Definitions.hex_1d.hex_04.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RegularizedEisensteinLatticeSumQExpansion
import Theorems.hex_bf.hex_4e.Thm_GlobalTheory_LatQ_sum_range_eq_univ
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv



set_option autoImplicit false
open UpperHalfPlane Complex MeasureTheory CongruenceSubgroup GlobalTheory.EisM UpperTheory.V.Af Filter Topology
open scoped MatrixGroups Real ComplexConjugate Manifold ModularForm
noncomputable section
open GlobalTheory GlobalTheory.LatQ
namespace GlobalTheory.LatQ
theorem _root_.solution (L : ℕ) (hL : 0 < L) (φ : ZMod L → ℂ) (d : ℤ) :
    ∑ r ∈ Finset.range L, φ ((d - r : ℤ) : ZMod L) = hat φ 0 := by
  have h1 : hat φ 0 = ∑ y ∈ Finset.range L, φ (y : ZMod L) := by simp [hat]
  rw [h1, sum_range_eq_univ L hL φ, sum_range_eq_univ L hL φ]
  · intro a ha b hb h
    simp only [Finset.coe_range, Set.mem_Iio] at ha hb
    have := congrArg ZMod.val h
    simp only [ZMod.val_natCast, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
    exact this
  · intro a ha b hb h
    simp only [Finset.coe_range, Set.mem_Iio] at ha hb
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h
    have h2 : (d - (b : ℤ)) - (d - (a : ℤ)) = (a : ℤ) - b := by ring
    rw [h2] at h
    have h3 := Int.eq_zero_of_abs_lt_dvd h (by rw [abs_lt]; constructor <;> omega)
    omega
end GlobalTheory.LatQ
