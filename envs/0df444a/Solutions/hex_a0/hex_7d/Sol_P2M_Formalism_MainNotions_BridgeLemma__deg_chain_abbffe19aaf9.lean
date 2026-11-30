-- Prove2me | solution 1 for P2M_Formalism_MainNotions_BridgeLemma__deg_chain_abbffe19aaf9
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T10:38:06.455903+00:00
-- url     : https://prove2.me/submissions/f721e3b4-2d32-4cf2-8dd2-b61e7dae1af6

import Definitions.hex_fd.hex_75.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_DegIsFdegCayley
import Definitions.hex_17.hex_1b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_DegreeL2RangeHypothesis
import Theorems.hex_e6.hex_d1.Thm_P2M_Formalism_MainNotions_BridgeLemma__deg_hc_add_single_e6a1ea6e1ab7
import Theorems.hex_e6.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_frob
import Theorems.hex_93.hex_41.Thm_Formalism_QuantumDeterminants_fdegRatio
import Theorems.hex_2e.hex_06.Thm_P2M_Formalism_MainNotions_BridgeLemma__deg_epsI_empty_7c1a8ea498c4
import Theorems.hex_02.hex_73.Thm_P2M_Formalism_MainNotions_BridgeLemma__deg_epsI_insert_d38257d8aa69
import Theorems.hex_44.hex_58.Thm_P2M_Formalism_MainNotions_BridgeLemma__deg_fdeg_pos_6569ba9c91ac
import Theorems.hex_f3.hex_37.Thm_P2M_Formalism_MainNotions_BridgeLemma__deg_hc_diff_118f56f3e3ae
import Theorems.hex_71.hex_c0.Thm_P2M_Formalism_MainNotions_BridgeLemma__deg_ind_up_3f4c007db89d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma₂
open Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.MainNotions.S.Cnt Formalism.MainNotions.BridgeLemma MeasureTheory
open scoped InnerProductSpace ENNReal
namespace Formalism.MainNotions.BridgeLemma₂
theorem _root_.solution {n : ℕ} {ε : Fin n → Bool} (D : D7) (h18 : OnePlaceEstimates.adm18 D) (h90 : OnePlaceEstimates.FormalDegreeRatioAlt D) {μ : Fin n → ℝ}
    (hμ : IsHCParam μ) (hgap : ∀ I : Finset (Fin n), AllGaps (μ + epsI I) 2)
    (hL2 : ∀ I : Finset (Fin n), IsHCParam (μ + epsI I) → ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [CompleteSpace H] (σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)), IsDS ε (μ + epsI I) σ →
      ∀ v w : H, IsKFin ε σ v → IsKFin ε σ w →
        MemLp (fun g : Formalism.REAL.UJ ε => (frob (umat g) : ℂ) * coefOn σ v w g) 2 (Formalism.REAL.muG ε))
    (H0 : Type) [NormedAddCommGroup H0] [InnerProductSpace ℂ H0] [CompleteSpace H0]
    (σ0 : Matrix (Fin n) (Fin n) ℂ → (H0 →L[ℂ] H0)) (hDS0 : IsDS ε μ σ0) (v0 : H0) (hv0 : v0 ≠ 0)
    (hd0 : fdegOf (Formalism.REAL.muG ε) σ0 v0 ≠ 0) :
    ∀ I : Finset (Fin n), IsHCParam (μ + epsI I) →
      ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
        (σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)) (v : H), v ≠ 0 ∧ IsDS ε (μ + epsI I) σ ∧
          fdegOf (Formalism.REAL.muG ε) σ v / fdegOf (Formalism.REAL.muG ε) σ0 v0 = fdegHC (μ + epsI I) / fdegHC μ := by
  have hf0 := deg_fdeg_pos hμ
  refine deg_ind_up hμ _ ?_ ?_
  · refine ⟨H0, inferInstance, inferInstance, inferInstance, σ0, v0, hv0, ?_, ?_⟩
    · rw [deg_epsI_empty, add_zero]; exact hDS0
    · rw [deg_epsI_empty, add_zero, div_self hd0, div_self hf0.ne']
  · intro I a ha h1 h2 ih
    obtain ⟨H, i1, i2, i3, σ, v, hv, hDS, hr⟩ := ih
    obtain ⟨X, hX⟩ := h18 n ε (μ + epsI I) H σ h1 hDS (fun s => deg_hc_add_single h1 (hgap I) s)
    have haS : a ∈ X.Sm := (hX a).2 h2
    have hDSa := (X.ds a haS).2
    haveI : Nontrivial (X.Hs a) := hDSa.2.1
    obtain ⟨vs, hvs⟩ := exists_ne (0 : X.Hs a)
    have h9 := h90 n ε (μ + epsI I) H σ X h1 hDS (hL2 I h1 H σ hDS) a haS v vs hv hvs
    rw [← Formalism.QuantumDeterminants.fdegRatio n (μ + epsI I) a h1.1.injective (deg_hc_diff h1) h2.1.injective] at h9
    have hp1 := deg_fdeg_pos h1
    have hp2 := deg_fdeg_pos h2
    have hne : fdegOf (Formalism.REAL.muG ε) σ v ≠ 0 := by
      intro h0
      rw [h0, zero_div] at hr
      exact (div_pos hp1 hf0).ne hr
    refine ⟨X.Hs a, inferInstance, inferInstance, inferInstance, X.σs a, vs, hvs, ?_, ?_⟩
    · rw [deg_epsI_insert I a ha, ← add_assoc]; exact hDSa
    · rw [deg_epsI_insert I a ha, ← add_assoc]
      calc fdegOf (Formalism.REAL.muG ε) (X.σs a) vs / fdegOf (Formalism.REAL.muG ε) σ0 v0
          = (fdegOf (Formalism.REAL.muG ε) (X.σs a) vs / fdegOf (Formalism.REAL.muG ε) σ v) *
              (fdegOf (Formalism.REAL.muG ε) σ v / fdegOf (Formalism.REAL.muG ε) σ0 v0) := by field_simp
        _ = (fdegHC (μ + epsI I + Pi.single a 1) / fdegHC (μ + epsI I)) * (fdegHC (μ + epsI I) / fdegHC μ) := by
            rw [h9, hr]
        _ = fdegHC (μ + epsI I + Pi.single a 1) / fdegHC μ := by field_simp
end Formalism.MainNotions.BridgeLemma₂
