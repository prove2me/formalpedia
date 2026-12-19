-- Prove2me | solution 1 for CrystallineSemistableComparison.facts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-19T01:46:20.463204+00:00
-- url     : https://prove2.me/submissions/41639744-5dfe-43b7-8a4f-2b4e1fbb71cf

import Mathlib
import Definitions.hex_a8.hex_0c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_BcrisRegularPeriodRing
import Definitions.hex_47.hex_2c.Def_Development_WeilBound_RepresentationTheoryGL_PeriodRingBases_FixedBaseSurjectivity_Imports
import Definitions.hex_0c.hex_f3.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_TranscendentalPeriodUnits_IsUOfIsUnit
import Theorems.hex_98.hex_e5.Thm_CrystallineSemistableComparison_loc_abs
import Theorems.hex_f5.hex_63.Thm_P2M_CrystallineSemistableComparison__D_qQ_3b90896f9b65
import Theorems.hex_dc.hex_c3.Thm_P2M_CrystallineSemistableComparison__D_tQ_ada36fdc053f
import Theorems.hex_7b.hex_e3.Thm_CrystallineSemistableComparison_qQ_mul_inv
import Theorems.hex_33.hex_8a.Thm_DeRhamTwist_Twist_tQ_ne
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_76.hex_8c.Thm_GroundTheory_PAdicHodge_ACris_gal_smul_def
import Theorems.hex_b4.hex_7e.Thm_GroundTheory_PAdicHodge_ACris_iota_gal_smul
import Theorems.hex_40.hex_81.Thm_GroundTheory_PAdicHodge_ACris_iota_padicInt
import Theorems.hex_f9.hex_04.Thm_GroundTheory_PAdicHodge_ACris_phi_periodT_eq_mul
import Theorems.hex_e4.hex_c4.Thm_GroundTheory_PAdicHodge_AInf_gal_smul_def
import Theorems.hex_e4.hex_ff.Thm_P2M_DeRhamTwist_Twist__D_tQ_18fbee196a1b
import Theorems.hex_07.hex_7e.Thm_P2M_Formalism_BasicNotions_CmpTie_Compat__D_7a1f5880eda7
import Theorems.hex_97.hex_30.Thm_period_ring_base_base


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Formalism.Per6 GroundTheory.PAdicHodge DeRhamPotentiallySemistable.DRPst
open CrystallineSemistableComparison
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
namespace CrystallineSemistableComparison
theorem _root_.solution : PeriodRingFacts := fun l _ K =>
  { i_σ := fun g a => by
      show algebraMap (BdRp l) (BdR l) (ACris.iota ℂ_[l] l (ACris.galCris (IntermediateField.fixingSubgroupEquiv K g) a)) =
        galBdRField (IntermediateField.fixingSubgroupEquiv K g) (algebraMap (BdRp l) (BdR l) (ACris.iota ℂ_[l] l a))
      rw [galBdRField_algebraMap, ← ACris.gal_smul_def, ACris.iota_gal_smul]
    thetaSetup_structureMap_comp := fun z => by
      show algebraMap (BdRp l) (BdR l) (ACris.iota ℂ_[l] l (algebraMap (AInf ℂ_[l] l) (ACris.ACris ℂ_[l] l)
        (IsPerfectoidField.padicIntToWitt l z))) = algebraMap (BdRp l) (BdR l) (algebraMap ℚ_[l] (BdRp l) (z : ℚ_[l]))
      rw [ACris.iota_padicInt]
    frobenius_period := ACris.phi_periodT_eq_mul (untilt_epsilon (p := l))
    t_ne := DeRhamTwist.Twist.tQ_ne
    t_mem := ⟨ACris.iota ℂ_[l] l (tA l), rfl⟩
    q_mem := fun z => ⟨algebraMap ℚ_[l] (BdRp l) z, rfl⟩
    o_mem := fun k => ⟨_, rfl⟩
    σ_q := fun g z => σD_qQ g.1 z
    σ_mem := fun g x hx => (period_ring_base.base l).plus_σ g.1 x hx
    galois_t_transform := fun g => by
      have hχ : period_ring_base.χ g.1 ≠ 0 := by
        intro h0
        have h1 := σD_tQ (l := l) g.1
        rw [h0, map_zero, zero_mul, map_eq_zero_iff _ (σD g.1).injective] at h1
        exact DeRhamTwist.Twist.tQ_ne h1
      refine ⟨qQ l (period_ring_base.χ g.1), ⟨⟨_, rfl⟩, qQ l (period_ring_base.χ g.1)⁻¹, ⟨_, rfl⟩, ?_⟩, σD_tQ g.1⟩
      exact qQ_mul_inv hχ
    loc := fun x hx y hy h => loc_abs (algebraMap (BdRp l) (BdR l)) (IsFractionRing.injective _ _) x y hx hy h }
end CrystallineSemistableComparison
