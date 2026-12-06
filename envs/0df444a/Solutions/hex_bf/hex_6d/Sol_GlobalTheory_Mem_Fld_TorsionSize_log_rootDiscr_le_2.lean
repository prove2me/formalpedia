-- Prove2me | solution 2 for GlobalTheory.Mem.Fld.TorsionSize.log_rootDiscr_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-05T18:48:05.275424+00:00
-- url     : https://prove2.me/submissions/d5398a6a-0184-4217-a91e-c0b74a57cb92

import Mathlib
import Definitions.hex_cd.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FixedCoefficientFieldInComplex
import Definitions.hex_80.hex_8f.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_JointQ
import Definitions.hex_92.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CmQuadraticFormEqAlternatingForm
import Definitions.hex_ab.hex_68.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTorsionParamLattice
import Definitions.hex_95.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DiscFieldEqTorsionField
import Definitions.hex_7e.hex_50.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DvdDiscrTorsionField
import Definitions.hex_d1.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnramInIffDifferentIdealEqTop
import Definitions.hex_c9.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AbelianUnramIn
import Definitions.hex_32.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsIsRayIntermediateField
import Definitions.hex_b7.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsImagQuadraticHost
import Definitions.hex_ba.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_NatCastMulFinrankMemDifferentIdeal
import Definitions.hex_73.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_LogRootDiscrLeOfNatCastMemDifferentIdeal
import Definitions.hex_ad.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HeckeIdealEqOfRay
import Definitions.hex_74.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPrimeDvdNatCastMem
import Definitions.hex_93.hex_52.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FieldDatumSizeLogDiscriminant
import Theorems.hex_c1.hex_bd.Thm_GlobalTheory_Mem_Fld_TorsionSize_unramIn_of_discr
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_18.hex_20.Thm_GlobalTheory_DifferentBound_natCast_mul_finrank_mem_differentIdeal
import Theorems.hex_7c.hex_8f.Thm_GlobalTheory_UnramDiscr_unramIn_iff_natAbs_discr
import Theorems.hex_71.hex_b7.Thm_GlobalTheory_log_rootDiscr_le_of_natCast_mem_differentIdeal
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_1e.hex_12.Thm_Reformulated_AutPerF_Acris_log_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Host GlobalTheory.NT GlobalTheory.Mem GlobalTheory.Mem.Fld GlobalTheory.FieldSize
open scoped IntermediateField
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Fld GlobalTheory.Mem.Fld.TorsionSize
namespace GlobalTheory.Mem.Fld.TorsionSize
theorem _root_.solution (K H M : Type) [Field K] [NumberField K] [Field H] [NumberField H]
    [Field M] [NumberField M] [Algebra K H] [Algebra H M] [IsGalois K H] [IsGalois H M] (d : ℕ)
    (hd : 0 < d) (hK : Module.finrank ℚ K = 2) (hdK : (discr K).natAbs = d)
    (hu : ∀ 𝔭 : HeightOneSpectrum (𝓞 K), UnramIn H 𝔭)
    (h : ∀ p : ℕ, p.Prime → p ∣ (discr M).natAbs → p ∣ 6 * d ∨ p ∣ (discr H).natAbs) :
    Real.log |((discr M : ℤ) : ℝ)| / Module.finrank ℚ M ≤
      Real.log d / 2 + Real.log ((6 * d * Module.finrank H M : ℕ) : ℝ) := by
  have hH := (GlobalTheory.UnramDiscr.unramIn_iff_natAbs_discr K H).1 hu
  rw [hdK] at hH
  have h' : ∀ p : ℕ, p.Prime → p ∣ (discr M).natAbs → p ∣ 6 * d := by
    intro p hp hpd
    rcases h p hp hpd with h1 | h1
    · exact h1
    · rw [hH] at h1
      exact (hp.dvd_of_dvd_pow h1).mul_left 6
  have h1 := GlobalTheory.DifferentBound.natCast_mul_finrank_mem_differentIdeal H M (6 * d) (by omega)
    (unramIn_of_discr H M (6 * d) h')
  have h2 := GlobalTheory.log_rootDiscr_le_of_natCast_mem_differentIdeal H M _
    (Nat.mul_pos (by omega) Module.finrank_pos) h1
  refine h2.trans (add_le_add_left (le_of_eq ?_) _)
  have h3 : |((discr H : ℤ) : ℝ)| = (d : ℝ) ^ Module.finrank K H := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, hH]; push_cast; rfl
  have h4 : (Module.finrank K H : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Module.finrank_pos.ne'
  rw [h3, Real.log_pow, ← Module.finrank_mul_finrank ℚ K H, hK]
  push_cast
  field_simp
end GlobalTheory.Mem.Fld.TorsionSize
