-- Prove2me | solution 1 for CoverDenseAlt.CoverDense.exists_eval
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T23:19:01.021175+00:00
-- url     : https://prove2.me/submissions/3fe966a0-43c2-47f8-891e-2a01826af2ad

import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_43.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_JoinModelPointsProject
import Definitions.hex_ab.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNeZeroForallComplexPointExtend
import Definitions.hex_ff.hex_e8.Def_Development_WeilBound_CoreStatements_AmpleLineBundles_ExistsPointsOverNumberFields
import Theorems.hex_d1.hex_88.Thm_GlobalTheory_CompanionTheory_Ar_Ht_JoinFacts_isVal_ratio
import Theorems.hex_95.hex_a9.Thm_GlobalTheory_CompanionTheory_Ar_LocVal_homog_coordProd
import Theorems.hex_61.hex_50.Thm_GlobalTheory_CompanionTheory_Ar_LocVal_isVal_ratio
import Theorems.hex_83.hex_a9.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PullFormsGeneric_aeval_scale_ce8ed09d11e6


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo NumberField GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Small GlobalTheory.CompanionTheory.Ar.Cmp GlobalTheory.CompanionTheory.Ar.Ht
open CoverDenseAlt CoverDenseAlt.CoverDense
open GlobalTheory.CompanionTheory.Ar.LocVal (homog_mul homog_coordProd aeval_scale)
open GlobalTheory.CompanionTheory.Ar.Ht.JoinFacts
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
namespace CoverDenseAlt.CoverDense
theorem _root_.solution {y : (Σ k, ι k) → Ω} {c : ∀ k, ι k} {L : Type} [Field L] {w : (Σ k, ι k) → L}
    (hw : w ∈ ptsOver L (mCoordIdeal y)) (hwc : ∀ k, w ⟨k, c k⟩ ≠ 0) :
    ∃ φ : affRing y c →+* L, (∀ p, φ (affEl y c p) = w p / w ⟨p.1, c p.1⟩) ∧
      ∀ (b : affRing y c) (v : L), IsVal y w (b : Ω) v → φ b = v := by
  have hval : ∀ p, IsVal y w (aff y c p) (w p / w ⟨p.1, c p.1⟩) := fun p =>
    isVal_ratio hw p.1 (c p.1) p.2 (hwc p.1)
  have hB : affRing y c ≤ locRing y w := Subring.closure_le.mpr (by
    rintro _ ⟨p, rfl⟩
    exact ⟨_, hval p⟩)
  have hφ : ∀ (b : affRing y c) (v : L), IsVal y w (b : Ω) v →
      ((locHom hw).comp (Subring.inclusion hB)) b = v := fun b v hv => by
    rw [RingHom.comp_apply]
    exact locVal_eq (a := Subring.inclusion hB b) hw hv
  exact ⟨_, fun p => hφ _ _ (hval p), hφ⟩
end CoverDenseAlt.CoverDense
