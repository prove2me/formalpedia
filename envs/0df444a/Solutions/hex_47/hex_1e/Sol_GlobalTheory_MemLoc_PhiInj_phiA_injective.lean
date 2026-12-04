-- Prove2me | solution 1 for GlobalTheory.MemLoc.PhiInj.phiA_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T10:40:03.870146+00:00
-- url     : https://prove2.me/submissions/aa9296ba-97ee-432e-901e-fbc8b9891254

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_4e.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsCrisP
import Definitions.hex_4f.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_Acris0TorsionFree
import Definitions.hex_58.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FontaineThetaEqZeroIffFontaineXiElementDvd
import Definitions.hex_46.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCompatibleRootsOfUnityAndTiltPadic
import Definitions.hex_6b.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AinfIsDomainAndAinfInvPInjective
import Definitions.hex_c2.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FontaineXiPowSaturatedQuotientCompleteStatement
import Definitions.hex_19.hex_42.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BdRPlusIsDomainBdRIsFieldStatement
import Definitions.hex_04.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCanonicalAcrisToBdRPlusStatement
import Definitions.hex_16.hex_df.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CanonicalAcrisToBdRPlusUniqueEquivariantApproxStatement
import Definitions.hex_a9.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AcrisToBdRPlusInjectiveStatement
import Definitions.hex_62.hex_67.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsInjectiveBcrisToBdRStatement
import Definitions.hex_59.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AcrisMembershipSpanIffStatement
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_4e.hex_4f.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrisMaps
import Definitions.hex_65.hex_fa.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrisMapsLoc
import Definitions.hex_b3.hex_24.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrisLoc
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_f1.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemSpanPairPowSucc
import Definitions.hex_9f.hex_50.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FrobeniusPeriodRingInjective
import Theorems.hex_04.hex_be.Thm_GlobalTheory_FrobInj_bounded_mod
import Theorems.hex_73.hex_0f.Thm_GlobalTheory_MemLoc_PhiInj_exists_eps
import Theorems.hex_9e.hex_11.Thm_GlobalTheory_MemLoc_PhiInj_ev_alg
import Theorems.hex_a7.hex_42.Thm_GlobalTheory_MemLoc_PhiInj_eq_zero_of_ev
import Theorems.hex_b7.hex_ee.Thm_GlobalTheory_MemLoc_PhiInj_mem_kerP
import Theorems.hex_97.hex_5c.Thm_GlobalTheory_MemLoc_PhiInj_approx_mem
import Theorems.hex_ba.hex_58.Thm_EvaluationAlgebra_Bridge_ev_alg
import Theorems.hex_1c.hex_92.Thm_GlobalTheory_MemLoc_CrisUnique_ev_alg
import Theorems.hex_1d.hex_4f.Thm_GlobalTheory_MemLoc_PdModP_exists_eps
import Theorems.hex_db.hex_fb.Thm_GlobalTheory_MemLoc_acris_basic
import Theorems.hex_55.hex_b9.Thm_GlobalTheory_MemLoc_theta_eq_zero_iff_xi_dvd
import Theorems.hex_b4.hex_b5.Thm_GlobalTheory_RingBasics_isUnit_l
import Theorems.hex_03.hex_36.Thm_GlobalTheory_RingIface_ev_alg
import Theorems.hex_2f.hex_11.Thm_GlobalTheory_T_acrisToBdRPlus_injective
import Theorems.hex_c9.hex_5a.Thm_GlobalTheory_T_canonicalAcrisToBdRPlus_unique_equivariant_approx
import Theorems.hex_50.hex_7d.Thm_GlobalTheory_T_exists_canonical_acris_to_bdRPlus
import Theorems.hex_19.hex_3c.Thm_PrimeIsUnit_Bridge_RingBasics_isUnit_l
import Theorems.hex_eb.hex_c4.Thm_ReciprocityTheory_PGsh_exists_eps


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
open GlobalTheory GlobalTheory.MemLoc GlobalTheory.MemLoc.PhiInj
variable (l : ℕ) [Fact l.Prime]
set_option allowUnsafeReducibility true in
attribute [local irreducible] Per.Acris Per.Bcris
namespace GlobalTheory.MemLoc.PhiInj
theorem _root_.solution : Function.Injective (phiA l) := by
  obtain ⟨e, he⟩ := exists_eps l
  obtain ⟨q, hq⟩ := (GlobalTheory.RingBasics.isUnit_l l).exists_right_inv
  have hq' : algebraMap (Per.Ainf l) (Per.AinfP l) (l : Per.Ainf l) * q = 1 := by rwa [map_natCast]
  obtain ⟨j, hj⟩ := GlobalTheory.T.exists_canonical_acris_to_bdRPlus l
  rw [injective_iff_map_eq_zero]
  intro x hx
  apply GlobalTheory.T.acrisToBdRPlus_injective l j hj
  rw [map_zero]
  refine eq_zero_of_ev l _ fun n => (GlobalTheory.T.canonicalAcrisToBdRPlus_unique_equivariant_approx l j hj).2.2 n x 0 fun r => ?_
  obtain ⟨s, z, hs⟩ := (acris_basic l).2.2.1 x (r + n)
  obtain ⟨m, hm, e1⟩ := approx_mem l he hq x hx (r + n) s z hs
  obtain ⟨a, y, e2⟩ := GlobalTheory.FrobInj.bounded_mod hq' (xi e) n m hm
  refine ⟨s, (l : Per.Acris l) ^ n * z, -a, by rw [hs]; ring, ?_⟩
  have e3 : ((l : Per.BdRp l) ^ r * aDp l (-a)) = algebraMap (Per.AinfP l) (Per.BdRp l)
      ((l : Per.AinfP l) ^ r * algebraMap (Per.Ainf l) (Per.AinfP l) (-a)) := by
    rw [map_mul, map_pow, map_natCast]
    rfl
  rw [e3, zero_sub, ← map_neg, ev_alg, ev_alg, Ideal.Quotient.eq]
  have e4 : -(s : Per.AinfP l) - (l : Per.AinfP l) ^ r * algebraMap (Per.Ainf l) (Per.AinfP l) (-a) =
      algebraMap (Per.Ainf l) (Per.AinfP l) (xi e) ^ n * (-((l : Per.AinfP l) ^ r * y)) := by
    rw [map_natCast] at e2
    rw [e1, map_neg]
    linear_combination -(l : Per.AinfP l) ^ r * e2
  rw [e4]
  exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow
    (mem_kerP l _ ((theta_eq_zero_iff_xi_dvd l e he _).2 dvd_rfl)) n)
end GlobalTheory.MemLoc.PhiInj
