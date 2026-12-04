-- Prove2me | solution 1 for GlobalTheory.MemLoc.FundOnto.norm_theta_j_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T10:02:33.280216+00:00
-- url     : https://prove2.me/submissions/c95120fb-3014-431b-804e-92ad67c8babf

import Mathlib
import Definitions.hex_c5.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AcrisTorsionFreeComplete
import Definitions.hex_f5.hex_10.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BdRPlusFiltrationEqFontaineXiPow
import Definitions.hex_f1.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BdRPlusIsDomainBdRIsField
import Definitions.hex_5f.hex_70.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AcrisFrobeniusFontaineTEqMul
import Definitions.hex_29.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FontaineTIsUnitBcrisAndUniformizerBdRPlus
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_4e.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsCrisP
import Definitions.hex_4e.hex_4f.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrisMaps
import Definitions.hex_65.hex_fa.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrisMapsLoc
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_fc.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsLimitOfPowDvdSub
import Definitions.hex_cf.hex_62.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FundamentalMapSurjective
import Theorems.hex_86.hex_69.Thm_DividedPowerFiltrationIff_Bridge_mem_filtration_iff_mem_kerTheta_pow
import Theorems.hex_ba.hex_58.Thm_EvaluationAlgebra_Bridge_ev_alg
import Theorems.hex_1c.hex_92.Thm_GlobalTheory_MemLoc_CrisUnique_ev_alg
import Theorems.hex_db.hex_ac.Thm_GlobalTheory_MemLoc_LogFun_ev_alg
import Theorems.hex_17.hex_f0.Thm_GlobalTheory_MemLoc_thetaD_props
import Theorems.hex_07.hex_81.Thm_GlobalTheory_RingBasics_mem_OC
import Theorems.hex_4f.hex_82.Thm_GlobalTheory_RingBasics_p_ne_zero
import Theorems.hex_03.hex_36.Thm_GlobalTheory_RingIface_ev_alg
import Theorems.hex_d8.hex_8c.Thm_GlobalTheory_RingIface_mem_filtration_iff_mem_kerTheta_pow
import Theorems.hex_12.hex_3b.Thm_IntegralComplexMem_Bridge_RingBasics_mem_OC
import Theorems.hex_d6.hex_e5.Thm_PrimeNeZero_Bridge_RingBasics_p_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.MemLoc
open scoped Formalism.Per
open GlobalTheory GlobalTheory.MemLoc GlobalTheory.MemLoc.FundOnto
set_option allowUnsafeReducibility true in
attribute [local irreducible] Per.Acris Per.Bcris
variable (l : ℕ) [hl : Fact l.Prime]
variable {l}
namespace GlobalTheory.MemLoc.FundOnto
theorem _root_.solution (C : Core l) (x : Per.Acris l) : ‖Per.θD l (C.j x)‖ ≤ 1 := by
  obtain ⟨N, hN⟩ := C.j_cris.bdd 1
  have hb : ∀ y : Per.Acris l, ‖(l : ℂ_[l])‖ ^ N * ‖Per.θD l (C.j y)‖ ≤ 1 := by
    intro y
    obtain ⟨a, ha⟩ := hN y
    have h1 : Per.θD l (((l : ℕ) : Per.BdRp l) ^ N * C.j y) = Per.θD l (aDp l a) := by
      have h2 : Per.ev l 1 (aDp l a) = Ideal.Quotient.mk _ (algebraMap (Per.Ainf l) (Per.AinfP l) a) :=
        GlobalTheory.RingIface.ev_alg l 1 _
      rw [← sub_eq_zero, ← map_sub]
      refine ((thetaD_props l).2.1 _).2 ((GlobalTheory.RingIface.mem_filtration_iff_mem_kerTheta_pow l 1 _).2 ?_)
      rw [map_sub, ha, h2, sub_self]
    rw [map_mul, map_pow, map_natCast, (thetaD_props l).2.2.2.1 a] at h1
    rw [← norm_pow, ← norm_mul, h1]
    exact (GlobalTheory.RingBasics.mem_OC _).1 (Per.θ l a).2
  by_contra hx
  have hp : 0 < ‖(l : ℂ_[l])‖ ^ N := pow_pos (norm_pos_iff.2 GlobalTheory.RingBasics.p_ne_zero) N
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (‖(l : ℂ_[l])‖ ^ N)⁻¹ (not_le.1 hx)
  have := hb (x ^ n)
  rw [map_pow, map_pow, norm_pow] at this
  rw [inv_lt_iff_one_lt_mul₀' hp] at hn
  linarith
end GlobalTheory.MemLoc.FundOnto
