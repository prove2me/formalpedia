-- Prove2me | solution 1 for GlobalTheory.UnramifiedCrys.exists_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T11:24:31.123007+00:00
-- url     : https://prove2.me/submissions/0b0e20b2-0bcb-4d6d-81ef-0d64529e1c98

import Mathlib
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_8c.hex_75.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsMemWpNormSubLtOne
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_f5.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormSubLtOneOfFix
import Theorems.hex_94.hex_2c.Thm_GlobalTheory_UnramifiedCrys_exists_witt_coboundary
import Theorems.hex_1a.hex_39.Thm_GlobalTheory_UnramifiedCrys_eventually_actT_eq
import Theorems.hex_a0.hex_2e.Thm_GlobalTheory_UnramifiedCrys_norm_sub_lt_one_of_fix
import Theorems.hex_06.hex_e0.Thm_P2M_GlobalTheory_UnramifiedCrys__A_zlW_5886923879f7
import Theorems.hex_6c.hex_20.Thm_GlobalTheory_UnramifiedCrys_compactSpace_GK
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc
open scoped TensorProduct Topology
open GlobalTheory GlobalTheory.UnramifiedCrys
variable {l : ℕ} [hl : Fact l.Prime] {P : LocPrime l} (AI : LocAinf l P)
namespace GlobalTheory.UnramifiedCrys
theorem _root_.solution (T : LocTied l P AI) (K : FinExt l) (c : ↥(GK K) → ℤ_[l]) (hc : Continuous c)
    (hadd : ∀ g h, c (g * h) = c g + c h) (hI : ∀ g ∈ IK K, c g = 0) :
    ∃ b : P.R.B, ∀ g : ↥(GK K), P.actQ g b - b = algebraMap ℚ_[l] P.R.B (c g : ℚ_[l]) := by
  haveI := compactSpace_GK K
  obtain ⟨b, hb⟩ := exists_witt_coboundary (p := l) (AI.actT.comp (GK K).subtype)
    (fun y m hm hy => (continuous_subtype_val.tendsto (1 : ↥(GK K))).eventually
      (eventually_actT_eq AI y m hm hy)) c hc hadd
    (fun g hg => hI g (Subgroup.subset_closure fun x hx =>
      norm_sub_lt_one_of_fix AI g (fun m hm y hy => hg m hm y hy) x hx))
  refine ⟨AI.ιA b, fun g => ?_⟩
  rw [← AI.ιA_act, ← map_sub, ← ιA_zlW AI T, ← hb g]
  rfl
end GlobalTheory.UnramifiedCrys
