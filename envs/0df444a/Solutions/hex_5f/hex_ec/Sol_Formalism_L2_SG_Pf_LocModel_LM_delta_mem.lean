-- Prove2me | solution 1 for Formalism.L2.SG.Pf.LocModel.LM.delta_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T22:39:28.226071+00:00
-- url     : https://prove2.me/submissions/2c35df8e-af62-4fda-b299-65818180ee24

import Mathlib
import Definitions.hex_b1.hex_2e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DataCut
import Definitions.hex_53.hex_b3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_SupportProposition
import Definitions.hex_e5.hex_46.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_DataInst
import Definitions.hex_f8.hex_27.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_LocalModelsSplitCofinite
import Definitions.hex_d2.hex_e1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ProductFormulaHaar_BasisEApply
import Definitions.hex_6f.hex_e8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ProductFormulaHaar_DenEqOneOfForallPadicNormLeOne
import Definitions.hex_d0.hex_4a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalOrbitGerms
import Definitions.hex_5f.hex_47.Def_Formalism_DoubleCosetMeasures_LatticeCoset
import Definitions.hex_69.hex_43.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocModel
import Theorems.hex_c2.hex_da.Thm_Formalism_L2_SG_Pf_LocModel_LM_DeltaC_psiE_O
import Theorems.hex_6d.hex_a8.Thm_Formalism_L2_SG_Pf_LocModel_LM_mem_of_alg_mem
import Theorems.hex_bd.hex_8d.Thm_Formalism_FourierDecayAlt_P_A6x7_Ind_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_eb.hex_f9.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_GN_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.LocModel Formalism.L2.SG.Pf.LocModel.LM
open NumberField Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.CntLocal IsDedekindDomain
open Classical ValuativeRel
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.SG.Pf.LocModel.LM
theorem _root_.solution {D : Formalism.BasicNotions.D7} {δ : ∀ p : PlF D, (D.s.atP p).Fp}
    {M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep} {p : PlF D} (hA : Agree δ M p) :
    δ p ∈ 𝒪[(D.s.atP p).Fp] := by
  obtain ⟨_, hδ0, _, hO, hpsi, _⟩ := hA
  apply mem_of_alg_mem
  have key := ((M p).L.additive_character_dual_ring (algebraMap (D.s.atP p).Fp (D.s.atP p).Ep (δ p))).1
  rw [hO] at key
  apply key
  intro y hy
  rw [hpsi]
  have e : -(algebraMap (D.s.atP p).Fp (D.s.atP p).Ep (δ p) * y *
      algebraMap (D.s.atP p).Fp (D.s.atP p).Ep (δ p)⁻¹) = -y := by
    rw [mul_comm (algebraMap (D.s.atP p).Fp (D.s.atP p).Ep (δ p)) y, mul_assoc, ← map_mul,
      mul_inv_cancel₀ hδ0, map_one, mul_one]
  rw [e]
  exact DeltaC.psiE_O (D.s.atP p) (neg_mem hy)
end Formalism.L2.SG.Pf.LocModel.LM
