-- Prove2me | solution 1 for Formalism.L2.SG.Pf.LocOrbSumPf.locOrbSum_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T12:41:48.042485+00:00
-- url     : https://prove2.me/submissions/bcd80246-51a5-446e-be95-101ee9fe5a83

import Definitions.hex_a5.hex_78.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocOrbSumPf
import Definitions.hex_8d.hex_9a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocOrbSumGlue
import Theorems.hex_02.hex_63.Thm_Formalism_L2_SG_Pf_LocOrbSumPf_fL_hasSum
import Theorems.hex_af.hex_f0.Thm_Formalism_L2_SG_Pf_LocOrbSumPf_gL_hasSum
import Theorems.hex_56.hex_23.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Sm_mem
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.LocOrbSumPf
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef Formalism.L2.SG.DataCut MeasureTheory
open Formalism.L2.SG.LsDatumB
open Classical ValuativeRel
variable {D : Formalism.BasicNotions.D7}
namespace Formalism.L2.SG.Pf.LocOrbSumPf
theorem _root_.solution (M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep) (δ : ∀ p : PlF D, (D.s.atP p).Fp)
    (u u' : D.what₂.Word) (hS : ∀ p w, ModShift δ (D.mem u).A.T (D.mem u').A.T p w)
    (hO : ∀ (p : PlF D) (a : Loc.Pt (D.s.atP p).Ep (D.R.rS + 1)) (c : (M p).Cls D.R.rS), OrbCut (M p) a c)
    (hN : ∀ p, NAutNe M p) : LocOrbSum M δ u u' := by
  intro w _ p τ
  obtain ⟨h1, h2⟩ := fL_hasSum M δ _ _ p w (hS p w) (hO p) τ
  refine ⟨h1, h2, fun hτ => ?_⟩
  cases τ with
  | none => exact absurd rfl hτ
  | some c => exact gL_hasSum M δ _ _ p w c (hN p c) ⟨h1, h2⟩
end Formalism.L2.SG.Pf.LocOrbSumPf
