-- Prove2me | solution 1 for GlobalTheory.RealInd.Stages.isSplit_of_refine
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T11:28:49.086712+00:00
-- url     : https://prove2.me/submissions/7f433863-3e52-4a9f-a758-23133ad96dc4

import Mathlib
import Definitions.hex_33.hex_82.Def_Formalism_PeriodIntegrals_DSInfCharCap
import Definitions.hex_59.hex_a5.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_PseudoCoefficientSeparation
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_1a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementE
import Definitions.hex_8a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementB
import Definitions.hex_99.hex_4f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_LanglandsClassification
import Definitions.hex_d0.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RestrOfNotMem
import Definitions.hex_3a.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitTorusRefinedFlag
import Theorems.hex_5e.hex_19.Thm_GlobalTheory_RealInd_Stages_keeps_of_refine
import Theorems.hex_aa.hex_83.Thm_Formalism_REAL_Jm_mul_self
import Theorems.hex_00.hex_be.Thm_GlobalTheory_FlagMeas_UnipRad_inv_keeps
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_d1.hex_c5.Thm_GlobalTheory_RealInd_inv_mul_Jm
import Theorems.hex_94.hex_5b.Thm_GlobalTheory_RealIwasawa_uMat_inv_mul
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.FlagMeas GlobalTheory.GKModule GlobalTheory.RealInd GlobalTheory.OpTrace
open GlobalTheory.SmoothGlob (lieSet)
open GlobalTheory.Dec (IsHaarSub HasInfChar UEquiv gelfVal)
open GlobalTheory.Orb (IsPseudoCoeff ujMat ujRep)
open scoped InnerProductSpace
open PI.DSInfCharCap (actU Egl)
open GlobalTheory.RealInd.Stages Finset GlobalTheory.FlagMeas Formalism.REAL
open GlobalTheory GlobalTheory.RealInd GlobalTheory.RealInd.Stages
namespace GlobalTheory.RealInd.Stages
theorem _root_.solution {n a b : ℕ} {ε : Fin n → Bool} {j : Fin a → ℕ} {W : Flag n a} {W' : Flag n b}
    {β : Fin b → Fin a} {p : Fin (a + 1) → Fin (b + 1)} (hW : IsIsoFlag ε j W)
    (hW' : IsIsoFlag ε (fun _ => 1) W') (hp : ∀ i, W' (p i) = W i) (hl : W' (Fin.last b) = W (Fin.last a))
    (hβ : ∀ l i, β l = i ↔ p i.castSucc ≤ l.castSucc ∧ l.castSucc < p i.succ) {x : Fin a → ℝ} {t : UJ ε}
    (ht : IsSplit ε W x t) : IsSplit ε W' (x ∘ β) t := by
  have k1 := keeps_of_refine hW'.2.1 hp hl hβ ht.2.1 (fun y hy => (ht.1 _ y hy).1)
  have ht' := ht.opp hW
  have hoM : Monotone (opp ε W') := fun _ _ h => Submodule.map_mono (hW'.2.1 h)
  have k2 := keeps_of_refine (W := opp ε W) (W' := opp ε W') hoM
    (fun i => congrArg (fun V => V.map (Jm ε).mulVecLin) (hp i))
    (congrArg (fun V => V.map (Jm ε).mulVecLin) hl) hβ ht'.2.1 (fun y hy => (ht'.1 _ y hy).1)
  refine ⟨fun l y hy => ⟨k1 l y hy, ?_⟩, fun l y hy => ?_, ?_⟩
  · have hJ : (uMat t)ᴴ = Jm ε * uMat t⁻¹ * Jm ε := by
      rw [mul_assoc, inv_mul_Jm, ← mul_assoc, Jm_mul_self, one_mul]
    have hi := GlobalTheory.FlagLeviGroup.inv_keeps (GlobalTheory.FlagLeviGroup.uMat_inv_mul t) _ (k2 l)
    obtain ⟨z, hz, e⟩ := hi _ ⟨y, hy, rfl⟩
    rw [mulVecLin_apply, mulVecLin_apply] at e
    rw [hJ, ← mulVec_mulVec, ← mulVec_mulVec, ← e, mulVec_mulVec, Jm_mul_self, one_mulVec]
    exact hz
  · obtain ⟨h1, h2⟩ := (hβ l (β l)).1 rfl
    have hy' : y ∈ W (β l).succ := by
      rw [← hp]; exact hW'.2.1 (Fin.castSucc_lt_iff_succ_le.1 h2) hy
    have hs := ht.2.1 (β l) y hy'
    rw [← hp] at hs
    exact hW'.2.1 h1 hs
  · rw [hl]; exact ht.2.2
end GlobalTheory.RealInd.Stages
