-- Prove2me | solution 1 for GlobalTheory.DegCnt.DualPos.exists_skew
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T00:37:29.614116+00:00
-- url     : https://prove2.me/submissions/8f6cc811-e6a6-43ad-b48c-915daab93b10

import Mathlib
import Definitions.hex_cf.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FlagPairDefinitePartLattice
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_b9.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__MaxMass_96db7412d6455637
import Definitions.hex_9b.hex_36.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NormalFormDualOrthogonalLast
import Definitions.hex_1e.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairNormalFormGeometrySummaryStatement
import Definitions.hex_b0.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairIdealKillsDiscriminantModulesStatement
import Definitions.hex_a2.hex_52.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsLocalizedModuleSubtype
import Definitions.hex_8c.hex_00.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIntegerAddStarEqOneOfIsCMUnram
import Definitions.hex_ff.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairSplitTermNearReferenceBySkew
import Theorems.hex_6f.hex_3e.Thm_GlobalTheory_DegCnt_DualPos_pr_adj
import Theorems.hex_93.hex_1a.Thm_GlobalTheory_DegCnt_DualPos_pr_comp
import Theorems.hex_15.hex_28.Thm_GlobalTheory_DegCnt_DualPos_pr_mem
import Theorems.hex_83.hex_76.Thm_GlobalTheory_DegCnt_DualPos_pr_zero
import Theorems.hex_d0.hex_1c.Thm_GlobalTheory_DegCnt_DualPos_span_perp
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks



set_option autoImplicit false
open NumberField Formalism.HermitianLatticeCounting.S6 GlobalTheory.HermLat GlobalTheory.DegCnt
open scoped Pointwise ENNReal Classical
noncomputable section
open GlobalTheory GlobalTheory.DegCnt GlobalTheory.DegCnt.DualPos
variable {R K V : Type} [CommRing R] [Field K] [StarRing K] [Algebra R K] [AddCommGroup V] [Module K V]
  [Module R V] [IsScalarTower R K V]
namespace GlobalTheory.DegCnt.DualPos
theorem _root_.solution (H : HermSpace K V) {J : Type} [Fintype J] (e f : J → V)
    (hee : ∀ a b, H.B (e a) (e b) = 0) (Φ : V →ₗ[K] V) (t : K) :
    ∃ s : V ≃ₗ[K] V, (∀ x y, H.B (s x) (s y) = H.B x y) ∧ (∀ v, v - s v ∈ Submodule.span K (Set.range e)) ∧
      (∀ v, pr H e f v = 0 → s v = v) ∧
      ∀ v w, H.B (v - s v) w =
        star t * H.B (Φ (pr H e f v)) (pr H e f w) - t * H.B (pr H e f v) (Φ (pr H e f w)) := by
  set p := pr H e f with hp
  let N : V →ₗ[K] V := (star t • (pr H f e ∘ₗ Φ) - t • pr H (Φ ∘ f) e) ∘ₗ p
  have hN : ∀ v, N v = star t • pr H f e (Φ (p v)) - t • pr H (Φ ∘ f) e (p v) := fun v => rfl
  have hmem : ∀ v, N v ∈ Submodule.span K (Set.range e) := fun v => by
    rw [hN]
    exact Submodule.sub_mem _ (Submodule.smul_mem _ _ (pr_mem H _ _ _)) (Submodule.smul_mem _ _ (pr_mem H _ _ _))
  have h0 : ∀ v, p v = 0 → N v = 0 := fun v hv => by rw [hN, hv]; simp
  have hpN : ∀ v, p (N v) = 0 := fun v => pr_zero H e f fun b => span_perp H (fun a => hee a b) (hmem v)
  have hB : ∀ v w, H.B (N v) w = star t * H.B (Φ (p v)) (p w) - t * H.B (p v) (Φ (p w)) := fun v w => by
    rw [hN, map_sub, map_smul, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.smul_apply,
      pr_adj, pr_adj, pr_comp]
    rfl
  refine ⟨LinearEquiv.ofLinear (LinearMap.id - N) (LinearMap.id + N) ?_ ?_, ?_, ?_, ?_, ?_⟩
  · ext v; simp [h0 _ (hpN v)]
  · ext v; simp [h0 _ (hpN v)]
  · intro x y
    have e1 : H.B (N x) (N y) = 0 := by rw [hB, hpN]; simp
    have e2 : H.B x (N y) = - H.B (N x) y := by
      rw [← H.herm, hB, hB]; simp [H.herm]
    simp [e1, e2]
  · intro v; simpa using hmem v
  · intro v hv; simp [h0 v hv]
  · intro v w; simpa using hB v w
end GlobalTheory.DegCnt.DualPos
