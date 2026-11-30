-- Prove2me | solution 1 for GlobalTheory.Dec.IsTau.isURepOn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T00:25:19.556692+00:00
-- url     : https://prove2.me/submissions/9d6b5bf0-a323-4850-9e7a-32afec42f5aa

import Mathlib
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_2b.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_InnerRepK
import Definitions.hex_e3.hex_12.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_FderivIntegralApplyOfHolomorphicOfDominated
import Definitions.hex_5f.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PsiHolomorphicNearPositiveMatricesAtOne
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono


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
noncomputable section
open GlobalTheory GlobalTheory.Dec
variable {n : ℕ}
namespace GlobalTheory.Dec
namespace IsTau
theorem _root_.solution {ε : Fin n → Bool} {abelian₂ : Fin n → ℝ} {W : Type} [NormedAddCommGroup W]
    [InnerProductSpace ℂ W] {τ : Matrix (Fin n) (Fin n) ℂ → (W →L[ℂ] W)} {w : W} (h : IsTau ε abelian₂ τ w) :
    IsURepOn (Kset ε) τ := by
  obtain ⟨hfd, ⟨h1, hmul⟩, hdiff, hadj, -⟩ := h
  have hsub : ∀ g ∈ Formalism.REAL.Kset ε, g ∈ KC ε := fun g hg =>
    ⟨⟨⟨g, star g, Matrix.mem_unitaryGroup_iff.mp hg.1, Matrix.mem_unitaryGroup_iff'.mp hg.1⟩, rfl⟩, hg.2⟩
  refine ⟨⟨h1, fun a ha b hb => hmul a (hsub a ha) b (hsub b hb)⟩, ?_, ?_⟩
  · intro g hg v
    have hs : star g ∈ Formalism.REAL.Kset ε := Formalism.REAL.Kset_star ε hg
    have hgg : star g * g = 1 := Matrix.mem_unitaryGroup_iff'.mp hg.1
    have hc : (τ (star g)).comp (τ g) = 1 := by
      rw [← hmul _ (hsub _ hs) _ (hsub _ hg), hgg, h1]
    have hv : τ (star g) (τ g v) = v := by
      rw [← ContinuousLinearMap.comp_apply, hc, ContinuousLinearMap.one_apply]
    have hi : ⟪τ g v, τ g v⟫_ℂ = ⟪v, v⟫_ℂ := by
      rw [hadj g (hsub g hg) v (τ g v), ← Matrix.star_eq_conjTranspose, hv]
    have h2 : ‖τ g v‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ) v, hi]
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h2
  · intro v
    haveI := hfd
    let bs := stdOrthonormalBasis ℂ W
    have hco : ∀ u : W, ContinuousOn (fun g : Matrix (Fin n) (Fin n) ℂ => ⟪u, τ g v⟫_ℂ)
        (Formalism.REAL.Kset ε) :=
      fun u => (hdiff u v).continuousOn.mono (fun g hg => hsub g hg)
    have heq : (fun g => τ g v) = fun g => ∑ i, ⟪bs i, τ g v⟫_ℂ • bs i := by
      funext g; exact (bs.sum_repr' (τ g v)).symm
    rw [heq]
    exact continuousOn_finset_sum _ fun i _ => (hco (bs i)).smul continuousOn_const
end IsTau
end GlobalTheory.Dec
