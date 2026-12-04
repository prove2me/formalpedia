-- Prove2me | solution 1 for Formalism.L2.SG.Pf.LocModel.LM.delta_inv_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T20:05:55.691656+00:00
-- url     : https://prove2.me/submissions/334d9fa7-0c09-4ab0-afb2-746608544a28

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
import Theorems.hex_6d.hex_a8.Thm_Formalism_L2_SG_Pf_LocModel_LM_mem_of_alg_mem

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
    {M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep} {p : PlF D} (hA : Agree δ M p)
    (hD : ∀ z : (D.s.atP p).Ep, (∀ y ∈ (D.s.atP p).O, (D.s.atP p).psiE (z * y) = 1) → z ∈ (D.s.atP p).O) :
    (δ p)⁻¹ ∈ 𝒪[(D.s.atP p).Fp] := by
  obtain ⟨_, hδ0, _, hO, hpsi, _⟩ := hA
  apply mem_of_alg_mem
  apply hD
  intro y hy
  have h1 : (1 : (D.s.atP p).Ep) ∈ (M p).L.O := one_mem _
  have htriv := ((M p).L.additive_character_dual_ring 1).2 h1
  have h2 := htriv (-y) (by rw [hO]; exact neg_mem hy)
  rw [one_mul, hpsi] at h2
  convert h2 using 2
  ring
end Formalism.L2.SG.Pf.LocModel.LM
