-- Prove2me | solution 1 for Formalism.L2.SG.NGCut.StabilizerCovolume.uni_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T00:34:48.300077+00:00
-- url     : https://prove2.me/submissions/5c6b945a-e10b-45e5-ab83-3a0a14a87106

import Mathlib
import Definitions.hex_c2.hex_d6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_CovolOneCOf
import Definitions.hex_4b.hex_d5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_UniInjective
import Theorems.hex_28.hex_da.Thm_Formalism_L2_SG_NGCut_StabilizerCovolume_uni_injective
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_75.hex_50.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_InLieN_zero
import Theorems.hex_17.hex_7b.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_zero
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_8d.hex_d0.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_zero
import Theorems.hex_f4.hex_2f.Thm_UpperTheory_MU_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full Formalism.L2.SG.PackageTie2
  Formalism.L2.SG.NGCut.SplitEmbedding
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.NGCut Formalism.L2.SG.NGCut.StabilizerCovolume
variable {P : Type} [Fintype P] (ht : P → ℕ)
namespace Formalism.L2.SG.NGCut.StabilizerCovolume
theorem _root_.solution {A : (P → ℂ) →ₗ[ℂ] (P → ℂ)} (hA : IsUni ht A) :
    ∃ B : (P → ℂ) →ₗ[ℂ] (P → ℂ), (∀ x, A (B x) = x) ∧ (∀ x, B (A x) = x) ∧ IsUni ht B := by
  have hinj := uni_injective ht hA
  let e := LinearEquiv.ofInjectiveEndo A hinj
  refine ⟨e.symm.toLinearMap, fun x => e.apply_symm_apply x, fun x => e.symm_apply_apply x, ?_⟩
  have low : ∀ (x x' : P → ℂ) n, (∀ q, ht q < n → A x q = A x' q) → ∀ q, ht q < n → x q = x' q := by
    intro x x' n
    induction n with
    | zero => intro _ q hq; exact absurd hq (Nat.not_lt_zero _)
    | succ n ih =>
      intro hAx q hq
      have ih' := ih (fun r hr => hAx r (Nat.lt_succ_of_lt hr))
      rcases Nat.lt_succ_iff_lt_or_eq.1 hq with h | h
      · exact ih' q h
      · have h1 := hA x x' q (fun r hr => ih' r (h ▸ hr))
        rw [hAx q hq] at h1
        exact sub_right_injective h1
  intro y y' p hy
  have e1 : A (e.symm y) = y := e.apply_symm_apply y
  have e2 : A (e.symm y') = y' := e.apply_symm_apply y'
  have hx : ∀ q, ht q < ht p → e.symm y q = e.symm y' q :=
    low _ _ (ht p) (fun q hq => by rw [e1, e2]; exact hy q hq)
  have h1 := hA (e.symm y) (e.symm y') p hx
  rw [e1, e2] at h1
  show e.symm y p - y p = e.symm y' p - y' p
  linear_combination -h1
end Formalism.L2.SG.NGCut.StabilizerCovolume
