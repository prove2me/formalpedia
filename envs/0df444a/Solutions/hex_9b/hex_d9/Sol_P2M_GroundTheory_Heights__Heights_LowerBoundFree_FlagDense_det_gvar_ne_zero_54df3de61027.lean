-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagDense_det_gvar_ne_zero_54df3de61027
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T11:44:55.008379+00:00
-- url     : https://prove2.me/submissions/cdc8bb52-c9ae-4fb9-9e28-3d60fe962390

import Mathlib
import Definitions.hex_23.hex_f2.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_HypLine
import Definitions.hex_dc.hex_2e.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_HypLineMore
import Definitions.hex_dc.hex_8c.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_HypLineBis
import Definitions.hex_aa.hex_22.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_HypLineAlt
import Definitions.hex_ba.hex_96.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_HypLineTer
import Definitions.hex_a9.hex_74.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_EventuallyInFrameDomain
import Definitions.hex_0b.hex_89.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_MCoordIdealGenericPointEq
import Definitions.hex_8f.hex_5f.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PTwinFlagDense
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_44.hex_41.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagModelAlt_genPtR_inl_d73b63bd641a
import Theorems.hex_e9.hex_e3.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagModelAlt_genPtR_inr_78ac8ce6e15b
import Theorems.hex_7c.hex_15.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagModelAlt_stepTw_val_84e514208c45
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagModelAlt_genPtR_inl_d73b63bd641a
attribute [local simp] P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagModelAlt_genPtR_inr_78ac8ce6e15b
attribute [local simp] P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagModelAlt_stepTw_val_84e514208c45



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo FlagModelAlt
open GroundTheory.Heights₂.Heights.LowerBoundFree.FlagDense
namespace GroundTheory.Heights₂.Heights.LowerBoundFree.FlagDense
theorem _root_.solution {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ] {K : Type} [Fintype K] {ι : K → Type}
    [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω] [Algebra ℚ Ω] {E : Ψ → Type} [∀ τ, AddCommGroup (E τ)]
    [∀ τ, Module Ω (E τ)] (D : ComponentData II Ψ K ι Ω E) (τ : Ψ) :
    (Matrix.of fun a p => (X (Sum.inr (τ, a, p)) : MvPolynomial (GV D) ℂ)).det ≠ 0 := by
  classical
  let g : Fin D.N × Fin D.N → GV D := fun ap => Sum.inr (τ, ap.1, ap.2)
  have hg : Function.Injective g := by
    rintro ⟨a, p⟩ ⟨a', p'⟩ he
    simp only [g, Sum.inr.injEq, Prod.mk.injEq] at he
    rw [he.2.1, he.2.2]
  have e : (Matrix.of fun a p => (X (Sum.inr (τ, a, p)) : MvPolynomial (GV D) ℂ)) =
      (rename g).toRingHom.mapMatrix (Matrix.mvPolynomialX (Fin D.N) (Fin D.N) ℂ) := by
    ext a p
    simp [g, Matrix.mvPolynomialX]
  rw [e, ← RingHom.map_det]
  exact (map_ne_zero_iff _ (rename_injective g hg)).2 (Matrix.det_mvPolynomialX_ne_zero _ _)
end GroundTheory.Heights₂.Heights.LowerBoundFree.FlagDense
