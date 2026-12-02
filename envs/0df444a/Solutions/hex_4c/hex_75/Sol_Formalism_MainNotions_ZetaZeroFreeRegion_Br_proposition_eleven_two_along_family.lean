-- Prove2me | solution 1 for Formalism.MainNotions.ZetaZeroFreeRegion.Br.proposition_eleven_two_along_family
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T11:29:40.825149+00:00
-- url     : https://prove2.me/submissions/64d1952e-4a83-4d25-99a6-10f84c3d0347

import Definitions.hex_13.hex_d5.Def_Formalism_SharpRestriction_GlobalSchurBounds_ZetaZeroFreeRegion
import Definitions.hex_c1.hex_b5.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_ZetaZeroFreeRegion
import Definitions.hex_35.hex_d3.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_CMFieldLemmas
import Definitions.hex_be.hex_ca.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_RamificationTwoAndConjugationAtQAndD
import Definitions.hex_aa.hex_72.Def_Formalism_SharpRestriction_GlobalSchurBounds_Joints
import Definitions.hex_83.hex_fc.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_LipschitzWeightAndMinimum
import Definitions.hex_48.hex_95.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_GaloisMapComplexConjugation
import Definitions.hex_83.hex_4f.Def_Development_AutomorphicArithmetic_ConductorsKronecker_dataField
import Definitions.hex_d8.hex_ae.Def_Development_AutomorphicArithmetic_ConductorsKronecker_Imports
import Definitions.hex_a0.hex_41.Def_Development_AutomorphicArithmetic_ConductorsKronecker_kronecker
import Definitions.hex_d8.hex_0b.Def_Development_AutomorphicArithmetic_ConductorsKronecker_RecSurj
import Definitions.hex_ee.hex_30.Def_Development_AutomorphicArithmetic_ConductorsKronecker_InertiaD
import Definitions.hex_c9.hex_1d.Def_Development_AutomorphicArithmetic_ConductorsKronecker_ChCond
import Definitions.hex_e5.hex_5a.Def_Development_AutomorphicArithmetic_ConductorsKronecker_IsInertIff
import Definitions.hex_88.hex_cb.Def_Development_AutomorphicArithmetic_PrimitiveCosets_hostFactsS
import Definitions.hex_66.hex_ea.Def_Development_AutomorphicArithmetic_DedekindLFunctions_LandauTheorems_ChBalance
import Definitions.hex_c7.hex_8a.Def_Development_AutomorphicArithmetic_ConductorsKronecker_CostPropositionBasicBound
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
import Definitions.hex_05.hex_60.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_FrameFacts
import Definitions.hex_66.hex_68.Def_Formalism_SharpRestriction_GlobalSchurBounds_RamificationTwoAndConjugationAtQAndD
import Theorems.hex_8a.hex_50.Thm_Formalism_MainNotions_ZetaZeroFreeRegion_Br_largeX_ev
import Theorems.hex_d4.hex_dd.Thm_Formalism_MainNotions_ZetaZeroFreeRegion_Br_proposition_eleven_two_at_scale
import Theorems.hex_cf.hex_75.Thm_Formalism_LFunctionChainParameters_ThickSetMeanBounds_derivative_integral_all
import Theorems.hex_bf.hex_0e.Thm_P2M_UpperTheory_Comparison__hostFactsS_fb5313d5199c
import Theorems.hex_07.hex_42.Thm_UpperTheory_GL_dataField
import Theorems.hex_ca.hex_80.Thm_UpperTheory_GL_kronecker


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ZetaZeroFreeRegion Formalism.MainNotions.ZetaZeroFreeRegion.Br
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory Formalism.MainNotions Formalism.LFunctionChainParameters Finset
open scoped Pointwise ComplexConjugate
open Classical
variable (D : D7)
namespace Formalism.MainNotions.ZetaZeroFreeRegion.Br
theorem _root_.solution {ε : ℝ} (h0 : 0 < ε) (Fm : FamP ε) (C c CL : ℝ) (hC : 0 ≤ C) (hc : 0 < c)
    (h5 : ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x → ∀ i : Fm.Ix x, adm5 (Fm.D x i) (Fm.L x i).sc c)
    (h6 : ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x → ∀ i : Fm.Ix x, adm6 (Fm.D x i) (Fm.L x i).sc CL)
    (hS : ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x → ∀ i : Fm.Ix x,
      SizesAt (Fm.D x i) (Fm.L x i).sc (ε / 4) ∧ PlacesAt (Fm.D x i) (Fm.L x i).sc)
    (hT : ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x → ∃ i : Fm.Ix x, adm7 (Fm.D x i) (Fm.L x i).sc C) :
    ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x → Conclusion2 x ε (C + 3) := by
  obtain ⟨x5, H5⟩ := h5
  obtain ⟨x6, H6⟩ := h6
  obtain ⟨xS, HS⟩ := hS
  obtain ⟨xT, HT⟩ := hT
  obtain ⟨Cd, hCd0, hCd⟩ := ThickSetMeanBounds.derivative_integral_all
  obtain ⟨xL, HL⟩ := Filter.eventually_atTop.1 (largeX_ev ε c Cd CL h0 hc)
  refine ⟨max (max (max x5 x6) (max xS xT)) (max xL (Fm.x1 + 1)), fun x hx => ?_⟩
  have hx5 : x5 ≤ x := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)) hx
  have hx6 : x6 ≤ x := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)) hx
  have hxS : xS ≤ x := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)) hx
  have hxT : xT ≤ x := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)) hx
  have hxL : xL ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hx1 : Fm.x1 < x := by
    have := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
    linarith
  obtain ⟨i, hi⟩ := HT x hxT
  have ex : (Fm.L x i).sc.x = x := Fm.L_x x i hx1
  have ee : (Fm.L x i).sc.eps = ε := Fm.L_eps x i
  have := proposition_eleven_two_at_scale (Fm.D x i) (Fm.L x i).sc C c CL Cd hC hCd0 (hCd _ _ _)
    (H5 x hx5 i) (H6 x hx6 i) hi (by rw [ee]; exact (HS x hxS i).1) (HS x hxS i).2
    (by rw [ex, ee]; exact HL x hxL)
  rwa [ex, ee] at this
end Formalism.MainNotions.ZetaZeroFreeRegion.Br
