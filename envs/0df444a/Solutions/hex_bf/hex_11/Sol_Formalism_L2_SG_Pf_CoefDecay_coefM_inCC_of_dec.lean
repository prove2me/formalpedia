-- Prove2me | solution 1 for Formalism.L2.SG.Pf.CoefDecay.coefM_inCC_of_dec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-30T17:20:46.91522+00:00
-- url     : https://prove2.me/submissions/3df8ef5a-1ba9-4a8f-80ee-727a7d550d9d

import Definitions.hex_2c.hex_3e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CoefDecayA
import Definitions.hex_f9.hex_c3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LowestKTypeMultiplicity
import Definitions.hex_0f.hex_70.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_BetaCut
import Definitions.hex_e0.hex_21.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_InfinitesimalDecay_DecBoundOfCompact
import Definitions.hex_76.hex_ce.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CoefDecay
import Theorems.hex_7c.hex_a5.Thm_Formalism_L2_SG_Pf_CoefDecay_coefM_eq
import Theorems.hex_3e.hex_9b.Thm_Formalism_L2_SG_Pf_CoefDecay_dsigW_smooth
import Theorems.hex_61.hex_a1.Thm_Formalism_L2_SG_Pf_CoefDecay_ss_cf
import Theorems.hex_15.hex_97.Thm_Formalism_L2_SG_Pf_CoefDecay_dLR_cf
import Theorems.hex_a5.hex_c0.Thm_Formalism_L2_SG_Pf_CoefDecay_inCC_of_CCw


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
theorem _root_.solution (hσ : Formalism.MainNotions.S.IsURepOn (B.GV k r) σ) {A : ℝ}
    (hdec : ∀ a ∈ Formalism.MainNotions.S.smoothVecs (k := k) (r := r) σ, ∀ b ∈ Formalism.MainNotions.S.smoothVecs (k := k) (r := r) σ,
      ∃ C : ℝ, ∀ g ∈ B.GV k r, B.gN g ^ A * ‖⟪a, σ g b⟫_ℂ‖ ≤ C)
    {v v' : H} (hv : v ∈ Formalism.MainNotions.S.smoothVecs (k := k) (r := r) σ)
    (hv' : v' ∈ Formalism.MainNotions.S.smoothVecs (k := k) (r := r) σ) (ξ : Wp) (ξ' : Wq) (m : ℕ) :
    B.InCC (k := k) (r := r) A m (Formalism.MainNotions.S.Pv.BetaCut.coefM σ v v' ξ ξ') := by
  rw [coefM_eq]
  refine inCC_of_CCw ⟨ss_cf hv' v _, fun u w hu hw => ?_⟩ m
  have hu' : ∀ X ∈ u, Formalism.MainNotions.S.InLieHpk k r X := fun X hX => (hu X hX).1
  have hw' : ∀ X ∈ w, Formalism.MainNotions.S.InLieHpk k r X := fun X hX => (hw X hX).1
  obtain ⟨C, hC⟩ := hdec _ (dsigW_smooth hσ hv u hu') _ (dsigW_smooth hσ hv' w hw')
  refine ⟨C * ‖rk1 ξ ξ'‖, fun g hg => ?_⟩
  rw [dLR_cf hσ hv hv' _ u w hu' hw' g hg]
  show B.gN g ^ A * ‖⟪Formalism.MainNotions.S.dsigW σ u v, σ g (Formalism.MainNotions.S.dsigW σ w v')⟫_ℂ • rk1 ξ ξ'‖ ≤ _
  rw [norm_smul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hC g hg) (norm_nonneg _)
end Formalism.L2.SG.Pf.CoefDecay
