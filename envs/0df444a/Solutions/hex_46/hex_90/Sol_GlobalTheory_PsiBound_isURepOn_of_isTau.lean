-- Prove2me | solution 1 for GlobalTheory.PsiBound.isURepOn_of_isTau
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T14:23:51.142065+00:00
-- url     : https://prove2.me/submissions/b3011457-d2e6-4a95-bf4f-b2d415bfcd56

import Mathlib
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_e2.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ProdLeadMinorDecay
import Definitions.hex_2b.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_InnerRepK
import Definitions.hex_5f.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsURepOnOfIsTau
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_cc.hex_f5.Thm_GlobalTheory_Dec_FormF_K_KC


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec GlobalTheory.Dec.FormF
open scoped InnerProductSpace ComplexOrder
open GlobalTheory GlobalTheory.PsiBound
variable {n : ℕ} {ε : Fin n → Bool} {abelian₂ : Fin n → ℝ} {W : Type} [NormedAddCommGroup W]
  [InnerProductSpace ℂ W] {τ : Matrix (Fin n) (Fin n) ℂ → (W →L[ℂ] W)} {w : W}
namespace GlobalTheory.PsiBound
theorem _root_.solution (h : IsTau ε abelian₂ τ w) : IsURepOn (Kset ε) τ := by
  obtain ⟨hW, hrep, hdiff, hadj, -⟩ := h
  refine ⟨⟨hrep.1, fun a ha b hb => hrep.2 a (K_KC ha) b (K_KC hb)⟩, fun g hg v => ?_, fun v => ?_⟩
  · have h1 := hadj g (K_KC hg) v (τ g v)
    have h2 : gᴴ * g = 1 := Unitary.star_mul_self_of_mem hg.1
    rw [← ContinuousLinearMap.comp_apply, ← hrep.2 gᴴ (K_KC (Kset_star ε hg)) g (K_KC hg), h2, hrep.1,
      ContinuousLinearMap.one_apply] at h1
    rw [@norm_eq_sqrt_re_inner ℂ, h1, ← @norm_eq_sqrt_re_inner ℂ]
  · let b := stdOrthonormalBasis ℂ W
    have e : (fun k => τ k v) = fun k => ∑ i, ⟪b i, τ k v⟫_ℂ • b i :=
      funext fun k => (b.sum_repr' _).symm
    rw [e]
    refine continuousOn_finset_sum _ fun i _ => ContinuousOn.smul ?_ continuousOn_const
    exact (hdiff (b i) v).continuousOn.mono fun k hk => K_KC hk
end GlobalTheory.PsiBound
