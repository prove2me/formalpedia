-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.gap_of_hyp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T20:44:32.902986+00:00
-- url     : https://prove2.me/submissions/4eb4a0a5-d2b0-477b-b257-191ce28f6e95

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_4c.hex_af.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_StandardHypothesesOfScaleHyp
import Definitions.hex_29.hex_e7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_TopsChoicePartA
import Definitions.hex_51.hex_34.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalBesselAndTopKernel
import Definitions.hex_54.hex_e2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LocalVolumePositivity
import Definitions.hex_d4.hex_5e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_SmoothBigCellSectionsExist
import Theorems.hex_e2.hex_5c.Thm_Formalism_MainNotions_BridgeLemma_std_L_ge
import Theorems.hex_13.hex_f3.Thm_Formalism_MainNotions_BridgeLemma_std_castM
import Theorems.hex_35.hex_21.Thm_Formalism_MainNotions_BridgeLemma_std_ncgap
import Theorems.hex_a2.hex_5a.Thm_Formalism_MainNotions_BridgeLemma_std_num_nc


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups Formalism.MainNotions.S.LocalFrameAxioms Formalism.MainNotions.LocalBesselAndTopKernel Formalism.QuantumDeterminants NumberField IsDedekindDomain ValuativeRel
open scoped ENNReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution {large₂ : SizeData₂ D} {CA C0 C' Cl Cg cb Cu cT CT : ℝ} (hH : hyp D large₂ C0 C' Cl Cg cb Cu cT CT)
    (hCl : 8 ≤ Cl) (hm8 : (8 : ℝ) ≤ D.R.m) (hCA : 128 * |CA| ≤ D.R.m) (τ : D.what₂.Tau) :
    GapAtLeast (epsSH D.R) (lamSH D.R (D.hc τ))
      (CA * (D.R.m : ℝ) ^ ((9 : ℝ) / 2) * (Nlet D 5 * (D.R.r : ℝ) ^ 2 + (D.R.r : ℝ) ^ 3)) := by
  have H : Cnt.Hyp0 D large₂ C' Cl Cg cb Cu cT CT C0 := ⟨hH.2.1, hH.1, hH.2.2⟩
  have h1 := std_ncgap H τ
  obtain ⟨_, _, h3, h4, _⟩ := hH.2.1
  have hmN : 8 ≤ D.R.m := by exact_mod_cast hm8
  have hm4 : 8 * D.R.m ≤ D.R.m ^ 4 := by
    have : 8 ≤ D.R.m ^ 3 := le_trans (by omega) (Nat.le_self_pow (by norm_num) D.R.m)
    calc 8 * D.R.m ≤ D.R.m ^ 3 * D.R.m := Nat.mul_le_mul_right _ this
      _ = D.R.m ^ 4 := by ring
  have hkm : 8 * D.R.m ≤ D.R.k := le_trans hm4 (le_trans h3 h4)
  have hr : D.R.r = D.R.k + D.R.m - 1 := rfl
  have hmr : (D.R.m : ℝ) ≤ D.R.r := by exact_mod_cast (by omega : D.R.m ≤ D.R.r)
  have hf1 : (1 : ℝ) ≤ D.R.f := by
    have : 1 ≤ D.R.f := le_trans (Nat.one_le_pow _ _ (by omega)) h3
    exact_mod_cast this
  have hNl : Nlet D 5 = 10 * (D.R.m : ℝ) := by
    rw [← std_castM D]; unfold Nlet; push_cast; ring
  have hN2 : Nlet D 5 ≤ 2 * (D.R.r : ℝ) := by
    rw [hNl]
    have : 10 * D.R.m ≤ 2 * D.R.r := by omega
    exact_mod_cast this
  have hnum := std_num_nc CA Cl D.R.m D.R.r D.R.f large₂.sc.L (Nlet D 5) hm8 hmr hCA hCl hf1 (std_L_ge D large₂)
    (by rw [hNl]; positivity) hN2
  intro a b hab
  exact le_trans hnum (h1 a b hab)
end Formalism.MainNotions.BridgeLemma
