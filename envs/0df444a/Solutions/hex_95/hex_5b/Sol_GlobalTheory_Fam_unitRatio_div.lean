-- Prove2me | solution 1 for GlobalTheory.Fam.unitRatio_div
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-08T05:41:55.709988+00:00
-- url     : https://prove2.me/submissions/cb007ca2-790d-416d-820d-a57e74a7366d

import Definitions.hex_07.hex_1a.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RatioParts
import Definitions.hex_08.hex_48.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_VacOfShape
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_62.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleDiscreteSeriesOfHasParam
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_54.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsRootOfSUnitRatioUpToRootOfUnityClosureLaws
import Theorems.hex_a0.hex_42.Thm_GlobalTheory_Fam_padicValRat_pow_div_pow_ne_zero_imp
import Theorems.hex_88.hex_30.Thm_GlobalTheory_Fam_unitRatio_ne_zero
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.SeeSaw GlobalTheory.FinPl GlobalTheory.Fam ValuativeRel IsLocalRing
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Fam
namespace GlobalTheory.Fam
theorem _root_.solution {S : ℕ → Prop} {x y x' y' : ℂ} (h : UnitRatio S x y) (h' : UnitRatio S x' y') :
    UnitRatio S (x / x') (y / y') := by
  have hx' := unitRatio_ne_zero h'
  obtain ⟨hy, n, hn, r, hr, he, hS⟩ := h
  obtain ⟨hy', n', hn', r', hr', he', hS'⟩ := h'
  refine ⟨div_ne_zero hy hy', n * n', Nat.mul_pos hn hn', r ^ n' / r' ^ n,
    div_ne_zero (pow_ne_zero _ hr) (pow_ne_zero _ hr'), ?_, ?_⟩
  · have : x / x' / (y / y') = (x / y) / (x' / y') := by field_simp
    rw [this, div_pow, pow_mul, pow_mul, he, ← pow_mul, mul_comm n n', pow_mul, he']
    push_cast; ring
  · intro p hp hv
    rcases padicValRat_pow_div_pow_ne_zero_imp hr hr' n' n p hp hv with h1 | h1
    · exact hS p hp h1
    · exact hS' p hp h1
end GlobalTheory.Fam
