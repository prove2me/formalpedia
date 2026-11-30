-- Prove2me | solution 1 for GlobalTheory.MomOne.ThetaDecomp.isTheta_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T13:39:08.972798+00:00
-- url     : https://prove2.me/submissions/7866e63b-0aef-4015-8673-48e1b264ab1d

import Mathlib
import Definitions.hex_1b.hex_aa.Def_Formalism_LocalToGlobal_KernelLattices_DeterminantCokernelCount_CokernelIndexFactors_StatementB
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_cf.hex_63.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_OpUConstMul
import Definitions.hex_30.hex_21.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_HeisenbergOperatorsOrthogonalFrameCoords
import Definitions.hex_03.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsCmThetaEqSumProdTranslates
import Theorems.hex_36.hex_eb.Thm_GlobalTheory_HeisOps_heisenberg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.MomOne Formalism.L2.Ker.JMB
open scoped ComplexConjugate BigOperators
open GlobalTheory GlobalTheory.MomOne GlobalTheory.MomOne.ThetaDecomp
namespace GlobalTheory.MomOne.ThetaDecomp
theorem _root_.solution {g : ℕ} (S : Setup g) (hS : S.Ok) (A : AddSubgroup S.La) [Fintype (S.La ⧸ A)]
    (G : (Fin g → ℂ) → ℂ) (hG : ContDiff ℂ ⊤ G) (hA : ∀ l ∈ A, opW S.d S.Hm l G = G) :
    S.IsTheta (fun z => ∑ c : S.La ⧸ A, opW S.d S.Hm (c.out : S.La) G z) := by
  obtain ⟨h1, -, h3, -⟩ := GlobalTheory.HeisOps.heisenberg g S.d S.Hm hS.1.pos hS.2.2.1.1
  have hW : ∀ (l l' : S.La) F, opW S.d S.Hm l (opW S.d S.Hm l' F) = opW S.d S.Hm (l + l' : S.La) F :=
    fun l l' F => (h1 l l' F).2.2 (hS.2.2.2.2.2.2.1 l l.2 l' l'.2)
  have hq : ∀ l l' : S.La, (l : S.La ⧸ A) = l' → opW S.d S.Hm l G = opW S.d S.Hm l' G := by
    intro l l' h
    have := hW l (-l + l') G
    rw [hA _ (QuotientAddGroup.eq.1 h), add_neg_cancel_left] at this
    exact this
  refine ⟨ContDiff.sum fun c _ => (h3 _ G hG).2, fun y hy => ?_⟩
  funext z
  rw [← Equiv.sum_comp (Equiv.addLeft ((⟨y, hy⟩ : S.La) : S.La ⧸ A))]
  have : opW S.d S.Hm y (fun z => ∑ c : S.La ⧸ A, opW S.d S.Hm (c.out : S.La) G z) z =
      ∑ c : S.La ⧸ A, opW S.d S.Hm y (opW S.d S.Hm (c.out : S.La) G) z := by
    simp only [opW.eq_1 S.d S.Hm y, opU.eq_1 S.Hm y, Finset.mul_sum, Finset.sum_mul]
  rw [this]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [hW ⟨y, hy⟩, hq]
  simp
end GlobalTheory.MomOne.ThetaDecomp
