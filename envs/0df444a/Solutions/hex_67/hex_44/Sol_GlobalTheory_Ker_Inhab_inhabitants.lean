-- Prove2me | solution 1 for GlobalTheory.Ker.Inhab.inhabitants
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T15:38:46.37153+00:00
-- url     : https://prove2.me/submissions/319cf755-2315-4f0d-9c17-24555618ba60

import Mathlib
import Definitions.hex_e9.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_MemMulAAOfTrace
import Definitions.hex_e5.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_SelfDualCLatP
import Definitions.hex_09.hex_92.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsCtxBase
import Theorems.hex_cf.hex_6a.Thm_GlobalTheory_Ker_Inhab_exists_ctx_base
import Theorems.hex_8e.hex_f1.Thm_GlobalTheory_Ker_Inhab_exists_ctx


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.L2.Pj
open MeasureTheory IsDedekindDomain NumberField Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.ThFr
open GlobalTheory.SW hiding Level
open scoped TensorProduct ComplexConjugate
open GlobalTheory GlobalTheory.Ker GlobalTheory.Ker.Inhab
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.Ker.Inhab
theorem _root_.solution :
    (∀ (D : D7) (S T : HSp D) (p q : ℕ) (L : Lt D.host.E T.rank), S.gram = 1 → Even S.rank → p + q = T.rank →
      T.SigOK → (∀ τ, T.sig (tauE D τ) = (p, q)) → IsSelfDualC T L →
      ∃ C : Ctx S T, C.X.p0 = p ∧ C.q0 = q ∧ IsAA C.X.Λ L ∧ ∃ B : C.Bas, C.IsB B) ∧
    ∀ (D : D7) (n p q : ℕ), ∃ (S T : HSp D) (C : Ctx S T), S.rank = 2 * n ∧ C.X.p0 = p ∧ C.q0 = q ∧ S.SigOK ∧
      T.SigOK ∧ ∃ (Lv : GlobalTheory.SW.Level C.X) (B : C.Bas) (f : WO S T → ℂ),
        IdemTwo Lv.w ∧ C.IsB B ∧ C.IsBase Lv B f :=
  ⟨exists_ctx, exists_ctx_base⟩
end GlobalTheory.Ker.Inhab
