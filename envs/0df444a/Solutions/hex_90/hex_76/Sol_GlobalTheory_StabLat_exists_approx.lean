-- Prove2me | solution 1 for GlobalTheory.StabLat.exists_approx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-07T21:07:40.584432+00:00
-- url     : https://prove2.me/submissions/e18478ee-0645-4b51-8d44-83998beb5d46

import Mathlib
import Definitions.hex_0f.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_T2SpaceAdelicGeneralLinearGroupNumberField
import Definitions.hex_8d.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteVolumeAdelicUnitaryQuotient
import Definitions.hex_cd.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsMulRightInvariantOfFundamentalDomain
import Definitions.hex_84.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_DefClassNum
import Definitions.hex_c0.hex_0b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IdeleClassFiniteness_BorelGL
import Definitions.hex_73.hex_a3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IdeleClassFiniteness_LatticeIdealNonzero
import Definitions.hex_3d.hex_23.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeLevelGenB
import Definitions.hex_fc.hex_bd.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicUnimodularity_ExistsNatLocal
import Definitions.hex_69.hex_44.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwLocGen
import Definitions.hex_b8.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLatticeStabilizerConjFiniteAdeleGLIntegral
import Theorems.hex_cf.hex_eb.Thm_GlobalTheory_StabLat_exists_den
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_84.hex_db.Thm_Formalism_L2_GlobalTheoryTheory_FiltrationBoundaryCriterion_CompactFixesLatticeTheory_AdeleIntA_exists_den
import Theorems.hex_bf.hex_f5.Thm_Formalism_L2_Pj_DatLin_exists_den
import Theorems.hex_dc.hex_82.Thm_Formalism_MainNotions_BridgeLevelGenB_dense_mod
import Theorems.hex_29.hex_81.Thm_GlobalTheory_HermDen_exists_den
import Theorems.hex_24.hex_a2.Thm_ReciprocityTheory_Gal_exists_den


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix MeasureTheory Topology
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.UnitaryBC GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL
noncomputable section
open GlobalTheory GlobalTheory.StabLat
variable {F : Type} [Field F] [NumberField F]
namespace GlobalTheory.StabLat
theorem _root_.solution (a : FiniteAdeleRing (𝓞 F) F) (M : ℕ) (hM : 0 < M) :
    ∃ f : F, ∃ c ∈ PIW.ClassFinD.Ohat F, a = algebraMap F _ f + (M : FiniteAdeleRing (𝓞 F) F) * c := by
  obtain ⟨N, hN, hNa⟩ := exists_den a
  obtain ⟨s, c, hc, hs⟩ := Formalism.MainNotions.BridgeLevelGenB.dense_mod (N * M) (Nat.mul_pos hN hM) _ (fun v => hNa v)
  refine ⟨algebraMap (𝓞 F) F s * (N : F)⁻¹, c, fun v => hc v, ?_⟩
  have hN0 : (N : F) ≠ 0 := by exact_mod_cast hN.ne'
  have hinv : algebraMap F (FiniteAdeleRing (𝓞 F) F) ((N : F)⁻¹) * (N : FiniteAdeleRing (𝓞 F) F) = 1 := by
    rw [← map_natCast (algebraMap F (FiniteAdeleRing (𝓞 F) F)), ← map_mul, inv_mul_cancel₀ hN0, map_one]
  calc a = algebraMap F _ ((N : F)⁻¹) * ((N : FiniteAdeleRing (𝓞 F) F) * a) := by rw [← mul_assoc, hinv, one_mul]
    _ = _ := by
      rw [hs, map_mul, Nat.cast_mul]
      linear_combination ((M : FiniteAdeleRing (𝓞 F) F) * c) * hinv
end GlobalTheory.StabLat
