-- Prove2me | solution 1 for GlobalTheory.CellRed.bessel_unip
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T14:19:29.84148+00:00
-- url     : https://prove2.me/submissions/52ee47b9-a8a5-4fb8-82f2-8bcfc8762269

import Mathlib
import Definitions.hex_c2.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_OnePlaceKF
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_83.hex_ba.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LeadMinorK
import Definitions.hex_97.hex_af.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_DegVand
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_cc.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OrbitalSquareEqHilbertSchmidtNormalisedVector
import Definitions.hex_4f.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUnipotentHaarMeasureRatioStatement
import Definitions.hex_48.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CutoffComputesBesselQuotientIntegral
import Definitions.hex_4a.hex_8c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselNeZeroOfCyclicOrbit
import Definitions.hex_da.hex_5e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SettingConstruction
import Definitions.hex_ba.hex_09.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AmplitudesRelevantCellMonomialRep
import Theorems.hex_17.hex_74.Thm_Formalism_FourierDecayAlt_P_B2x9_key
import Theorems.hex_10.hex_ed.Thm_Formalism_FourierDecayAlt_P_Dx2_Rad_one_UW
import Theorems.hex_b9.hex_77.Thm_Formalism_FourierDecayAlt_P_LongWeylElement_key
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_1d.hex_a0.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_In_key
import Theorems.hex_a8.hex_4c.Thm_Formalism_FourierDecayAlt_P_TranslationBesselVanishing_sigma_mul
import Theorems.hex_3e.hex_9f.Thm_Formalism_FourierDecayAlt_P_TranslationBesselVanishing_smooth_translate
import Theorems.hex_f2.hex_ab.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_key
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam
import Theorems.hex_f6.hex_6e.Thm_Formalism_QuantumDeterminants_nSubgroup
import Theorems.hex_ad.hex_e3.Thm_PI_StabSplit_UnipW_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.FourierDecayAlt Formalism.QuantumDeterminants Formalism.MainNotions.S Matrix MeasureTheory
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.CellRed
variable {k r : ℕ}
namespace GlobalTheory.CellRed
theorem _root_.solution {H Wp : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedAddCommGroup Wp]
    [NormedSpace ℂ Wp] {ε : Fin (2 * r + k + 1) → Bool} {lam : Fin (2 * r + k + 1) → ℝ}
    {σ : MatKR k r → (H →L[ℂ] H)} (hds : IsDSHpk k r ε lam σ) {z : Fin (2 * r + k + 1) → ℂ} {ψ : MatKR k r → ℂ}
    {π : MatKR k r → (Wp →L[ℂ] Wp)} {B : H → Wp} (hB : IsBesselMapSm z ψ σ π B) (h1 : ψ 1 ≠ 0) {v : H}
    (hv : v ∈ smoothVecs (k := k) (r := r) σ) {m x : MatKR k r} (hm : m ∈ Nset k r) (hx : x ∈ UH (Hpk k r)) :
    B (σ (m * x) v) = (ψ m / ψ 1) • B (σ x v) := by
  have hs : σ x v ∈ smoothVecs (k := k) (r := r) σ := P.TranslationBesselVanishing.smooth_translate hds hv hx
  have key : ∀ a ∈ Nset k r, B (σ (a * x) v) = ψ a • π 1 (B (σ x v)) := by
    intro a ha
    have := hB.2.2.1 1 (P.Dx2.Rad.one_UW z) a ha _ hs
    rw [Matrix.one_mul] at this
    rw [← this, P.TranslationBesselVanishing.sigma_mul hds ha.1 hx]
    rfl
  have e := key 1 (nSubgroup k r).1
  rw [Matrix.one_mul] at e
  rw [key m hm]
  conv_rhs => rw [e]
  rw [smul_smul, div_mul_cancel₀ _ h1]
end GlobalTheory.CellRed
