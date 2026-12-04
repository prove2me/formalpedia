-- Prove2me | solution 1 for GlobalTheory.FrameIsoReal.exists_frameIso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T06:16:55.765623+00:00
-- url     : https://prove2.me/submissions/431b1ab0-02b6-43d8-9c0f-a6c479af130c

import Mathlib
import Definitions.hex_0f.hex_8b.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_SingularValueFrame
import Definitions.hex_88.hex_53.Def_Formalism_LocalRingCardinality_SpanPowerMembership_SignSplitEquivInl
import Definitions.hex_ab.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsAuxiliaryPlaceNotMemFinset
import Definitions.hex_45.hex_c2.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_KoszulLowersPower
import Definitions.hex_5f.hex_38.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SignFrameUnitaryIso
import Theorems.hex_36.hex_d3.Thm_GlobalTheory_FrameIsoReal_frameEquiv_val
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_14.hex_b8.Thm_P2M_Formalism_BasicNotions_Examples__CD_coe_phi_846279105f53
import Theorems.hex_17.hex_21.Thm_P2M_Formalism_BasicNotions_Examples__CD_sign_split_equiv_inl_4ae9369d95e2
import Theorems.hex_82.hex_78.Thm_P2M_Formalism_BasicNotions_Examples__CD_sign_split_equiv_inr_b8e1d836d329


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.AdelicU
noncomputable section
open GlobalTheory GlobalTheory.FrameIsoReal
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {w : InfinitePlace F}
namespace GlobalTheory.FrameIsoReal
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (n : ℕ) (J : Matrix (Fin n) (Fin n) E) (w : InfinitePlace F)
    (τ : EmbOver E w) (ε : Fin n → Bool) (b : GL (Fin n) (w.Completion ⊗[F] E)),
    GlobalTheory.IndefiniteRowSideFullHecke.RealRankSubgroupMembership.IsSignFrame σ J ε b → ∃ Θ : GArch σ J w ≃ₜ* Formalism.BasicNotions.UpqT (Formalism.BasicNotions.Examples₂.CD.nT ε)
      (Formalism.BasicNotions.Examples₂.CD.nF ε), ∀ g, GlobalTheory.IndefiniteRowSideFullHecke.RealRankSubgroupMembership.inFrame σ J τ b g =
        Matrix.reindex (Formalism.BasicNotions.Examples₂.CD.e0 ε) (Formalism.BasicNotions.Examples₂.CD.e0 ε) (Formalism.BasicNotions.UpqT.mat (Θ g)) := by
  intro F E _ _ _ _ _ σ h n J w τ ε b hb
  refine ⟨(frameEquiv σ J h τ b hb).trans (blockEquiv ε).symm, fun g => ?_⟩
  rw [← frameEquiv_val σ J h τ b hb g, ← Formalism.BasicNotions.Examples₂.CD.coe_phi ε (Formalism.BasicNotions.Examples₂.CD.e0 ε) (Formalism.BasicNotions.Examples₂.CD.sign_split_equiv_inl ε)
    (Formalism.BasicNotions.Examples₂.CD.sign_split_equiv_inr ε)]
  exact congrArg (Formalism.REAL.coeMatrixAlt ε) ((blockEquiv ε).apply_symm_apply (frameEquiv σ J h τ b hb g)).symm
end GlobalTheory.FrameIsoReal
