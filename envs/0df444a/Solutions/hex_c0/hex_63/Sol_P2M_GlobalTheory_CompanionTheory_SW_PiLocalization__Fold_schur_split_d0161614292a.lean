-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_SW_PiLocalization__Fold_schur_split_d0161614292a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T10:55:24.704398+00:00
-- url     : https://prove2.me/submissions/4a5cf666-b772-4d0d-9dad-9a840eafa35c

import Mathlib
import Definitions.hex_c1.hex_ee.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_StageData
import Definitions.hex_0c.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OneVectorCcOfSiegelWeil
import Definitions.hex_d9.hex_72.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_CoordinateHomeomorphTensorProductMeasureStatement
import Definitions.hex_ad.hex_c7.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_HermitianMatricesLocallyCompactBorelStatement
import Definitions.hex_0f.hex_29.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_TensorLocallyCompactRingStatement
import Definitions.hex_27.hex_9e.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_CoordinateHaarMeasureStatement
import Definitions.hex_a7.hex_1a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_GramFiberConsProductIntegralStatement
import Definitions.hex_de.hex_d7.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_GramFiberConsProductDisintegrationStatement
import Definitions.hex_1e.hex_af.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_GramFiberMeasureGeneralRankExtensionStatement
import Definitions.hex_af.hex_2c.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_GramFiberConsProductFubiniStatement
import Definitions.hex_1d.hex_c1.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_GramFiberMeasureConsProductStatement
import Definitions.hex_e3.hex_a2.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_GramFiberConsProductPushforward
import Theorems.hex_46.hex_c4.Thm_P2M_GlobalTheory_CompanionTheory_SW_PiLocalization__Fold_schurM_eq_5aeb08d446e3
import Theorems.hex_d1.hex_08.Thm_P2M_GlobalTheory_CompanionTheory_SW_PiLocalization__schur_coe_f974b9be1078


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.PiLocalization₂ NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.PiLocalization₂ GlobalTheory.CompanionTheory.SW.PiLocalization₂.Fold
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (R : Type) [CommRing R] [Algebra F R] (σ : E →ₐ[F] E) {n : ℕ}
namespace GlobalTheory.CompanionTheory.SW.PiLocalization₂.Fold
theorem _root_.solution (hσ : IsCMExt F E σ) (t : F) (a : R → Rˣ) (S : HermR R σ (n + 1))
    (S'' : HermR R σ n)
    (h : ∀ i j, (S : Matrix (Fin (n + 1)) (Fin (n + 1)) (R ⊗[F] E)) i.succ j.succ =
      (S'' : Matrix (Fin n) (Fin n) (R ⊗[F] E)) i j) :
    schur R σ t a S = S'' - ⟨qM R σ t (cvec R t a (S : Matrix _ _ _)), qM_mem R σ hσ t _⟩ := by
  have hm : schurM R σ t a (S : Matrix (Fin (n + 1)) (Fin (n + 1)) (R ⊗[F] E)) =
      (S'' : Matrix (Fin n) (Fin n) (R ⊗[F] E)) - qM R σ t (cvec R t a (S : Matrix _ _ _)) := by
    funext i j
    rw [schurM_eq, h]
    rfl
  have hmem : schurM R σ t a (S : Matrix (Fin (n + 1)) (Fin (n + 1)) (R ⊗[F] E)) ∈ HermR R σ n := by
    rw [hm]
    exact sub_mem S''.2 (qM_mem R σ hσ t _)
  apply Subtype.ext
  rw [schur_coe R σ t a S hmem, hm]
  rfl
end GlobalTheory.CompanionTheory.SW.PiLocalization₂.Fold
