-- Prove2me | solution 1 for GlobalTheory.AdmLoc.CycWitness.exists_standing
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T01:18:25.832436+00:00
-- url     : https://prove2.me/submissions/764d7d12-fdab-4426-bfa0-7aca2b4f905e

import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_98.hex_d8.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_MkMemAdmissibleAtIffCocycle
import Definitions.hex_fd.hex_be.Def_Development_AbelianVarietyTheory_Counterexamples_NonGaloisSurvey_ReindexedFiltrationComparison
import Definitions.hex_0a.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyThetaOnBdRPlusPeriodData
import Definitions.hex_b4.hex_43.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DvrComplete
import Definitions.hex_87.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousCycOInvPow
import Theorems.hex_b0.hex_9c.Thm_P2M_GlobalTheory_AdmLoc_CycWitness_surj_K__92787a03d5ae
import Theorems.hex_d2.hex_0a.Thm_GlobalTheory_AdmLoc_CycWitness_surj_bot
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_b7.hex_5f.Thm_GlobalTheory_FinExtIntegers_dvr_complete
import Theorems.hex_f2.hex_5b.Thm_GlobalTheory_MemLoc_exists_good_situation
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AdmLoc GlobalTheory.AdmLoc.CycWitness
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Module TensorProduct
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.AdmLoc.CycWitness
theorem _root_.solution (hl : 5 ≤ l) (P : LocPrime l) :
    ∃ (LL : FinExt l) (emb : ZMod 1 → (↥(K0 (Formalism.MainNotions.LocalSituation.botExt l)) →ₐ[ℚ_[l]] ↥LL.1)) (lam : ↥(OL LL)),
      Standing P (Formalism.MainNotions.LocalSituation.botExt l) LL emb lam := by
  obtain ⟨LL, hL⟩ := GlobalTheory.MemLoc.exists_good_situation l (Formalism.MainNotions.LocalSituation.botExt l) 1 le_rfl
    (fun h => by omega) bot_le
  obtain ⟨_, -⟩ := GlobalTheory.FinExtIntegers.dvr_complete LL
  obtain ⟨lam, hlam⟩ := IsDiscreteValuationRing.exists_irreducible ↥(OL LL)
  have h0 : Function.Surjective (algebraMap ℚ_[l] ↥(K0 (Formalism.MainNotions.LocalSituation.botExt l))) := surj_K₀ surj_bot
  have hsub : ∀ f g : ↥(K0 (Formalism.MainNotions.LocalSituation.botExt l)) →ₐ[ℚ_[l]] ↥LL.1, f = g := fun f g =>
    AlgHom.ext fun x => by
      obtain ⟨q, rfl⟩ := h0 x
      rw [f.commutes, g.commutes]
  let e := AlgEquiv.ofBijective (Algebra.ofId ℚ_[l] ↥(K0 (Formalism.MainNotions.LocalSituation.botExt l)))
    ⟨(algebraMap ℚ_[l] _).injective, h0⟩
  refine ⟨LL, fun _ => (Algebra.ofId ℚ_[l] ↥LL.1).comp e.symm.toAlgHom, lam, hl,
    ⟨bot_le, by omega, hL LL le_rfl⟩, IntermediateField.finrank_bot.symm,
    ⟨fun _ _ _ => Subsingleton.elim _ _, fun f => ⟨0, hsub _ _⟩⟩, fun _ => hsub _ _, hlam⟩
end GlobalTheory.AdmLoc.CycWitness
