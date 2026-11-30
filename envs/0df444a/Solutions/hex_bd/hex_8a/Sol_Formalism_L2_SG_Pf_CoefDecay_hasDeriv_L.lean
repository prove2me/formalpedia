-- Prove2me | solution 1 for Formalism.L2.SG.Pf.CoefDecay.hasDeriv_L
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-30T17:16:50.369379+00:00
-- url     : https://prove2.me/submissions/c05560a8-b17c-4ada-8438-76787b574995

import Definitions.hex_2c.hex_3e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CoefDecayA
import Definitions.hex_f9.hex_c3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LowestKTypeMultiplicity
import Definitions.hex_0f.hex_70.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_BetaCut
import Definitions.hex_e0.hex_21.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_InfinitesimalDecay_DecBoundOfCompact
import Definitions.hex_76.hex_ce.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CoefDecay
import Theorems.hex_f3.hex_a1.Thm_Formalism_L2_SG_Pf_CoefDecay_inner_exp_move
import Theorems.hex_6f.hex_2f.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_dsigW_hasDeriv
import Theorems.hex_a7.hex_fc.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_exp_mem_UH
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_eb.hex_54.Thm_PI_WeylForKWork_DimensionInduction_Good_inner


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology
open scoped InnerProductSpace ContDiff
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.CoefDecay
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq]
variable {σ : B.Mat k r → (H →L[ℂ] H)}
namespace Formalism.L2.SG.Pf.CoefDecay
theorem _root_.solution (hσ : Formalism.MainNotions.S.IsURepOn (B.GV k r) σ) {v : H}
    (hv : Formalism.MainNotions.S.IsSmoothVec (k := k) (r := r) σ v) (u : List (B.Mat k r))
    (hu : ∀ X ∈ u, Formalism.MainNotions.S.InLieHpk k r X) {X : B.Mat k r} (hX : Formalism.MainNotions.S.InLieHpk k r X) (y : H)
    {g : B.Mat k r} (hg : g ∈ B.GV k r) :
    HasDerivAt (fun t : ℝ => ⟪Formalism.MainNotions.S.dsigW σ u v, σ (NormedSpace.exp (-((t : ℂ) • X)) * g) y⟫_ℂ)
      ⟪Formalism.MainNotions.S.dsigW σ (X :: u) v, σ g y⟫_ℂ 0 := by
  have hX' : Formalism.MainNotions.S.InLieHpk k r (-X) := by
    have h : Xᴴ * Hpk k r + Hpk k r * X = 0 := hX
    show (-X)ᴴ * Hpk k r + Hpk k r * (-X) = 0
    rw [Matrix.conjTranspose_neg, Matrix.neg_mul, Matrix.mul_neg, ← neg_add, h, neg_zero]
  have h1 := Formalism.MainNotions.LowestKTypeMultiplicity.dsigW_hasDeriv hσ hv u hu hX
  have h2 := h1.inner ℂ (hasDerivAt_const (0 : ℝ) (σ g y))
  rw [inner_zero_right, zero_add] at h2
  refine h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
  have he' : NormedSpace.exp (-((t : ℂ) • X)) ∈ B.GV k r := by
    rw [← smul_neg]; exact Formalism.MainNotions.LowestKTypeMultiplicity.exp_mem_UH hX' t
  show ⟪Formalism.MainNotions.S.dsigW σ u v, σ (NormedSpace.exp (-((t : ℂ) • X)) * g) y⟫_ℂ =
    ⟪σ (NormedSpace.exp ((t : ℂ) • X)) (Formalism.MainNotions.S.dsigW σ u v), σ g y⟫_ℂ
  rw [hσ.1.2 _ he' g hg]
  exact inner_exp_move hσ hX t _ _
end Formalism.L2.SG.Pf.CoefDecay
