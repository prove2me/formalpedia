-- Prove2me | solution 1 for Formalism.MainNotions.S.Pv.DegI.up_G
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T16:40:32.500186+00:00
-- url     : https://prove2.me/submissions/95fc1bfd-8e84-4a74-b1d6-ab283b32de76

import Definitions.hex_9e.hex_c6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_MemLpFrobCoef
import Definitions.hex_d2.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_DegIUp
import Theorems.hex_e6.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_frob
import Theorems.hex_79.hex_65.Thm_Formalism_MainNotions_BridgeDS3_discrete_series_unique_gapped
import Theorems.hex_6c.hex_78.Thm_Formalism_MainNotions_BridgeLemma_formal_degree_pos
import Theorems.hex_a0.hex_7d.Thm_P2M_Formalism_MainNotions_BridgeLemma__deg_chain_abbffe19aaf9
import Theorems.hex_d1.hex_dc.Thm_P2M_Formalism_MainNotions_BridgeLemma__deg_datum_e63633dbd31e
import Theorems.hex_da.hex_d3.Thm_P2M_Formalism_MainNotions_BridgeLemma__deg_fdegOf_equiv_37f1f9924285


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Pv Formalism.MainNotions.S.Pv.DegI
open Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.MainNotions.S.Cnt Formalism.MainNotions.BridgeLemma Formalism.MainNotions.BridgeLemma₂ Formalism.MainNotions.PlaceDegreeData MeasureTheory
open scoped InnerProductSpace ENNReal
variable [Fact Formalism.MainNotions.BridgeLemma₂.deg_DSUniqG]
namespace Formalism.MainNotions.S.Pv.DegI
theorem _root_.solution (D : D7) (h18 : OnePlaceEstimates.adm18 D) (h90 : OnePlaceEstimates.FormalDegreeRatioAlt D) {W : LocW D.R.k D.R.rS}
    {μ : Fin (2 * D.R.rS + D.R.k + 1) → ℝ} (I : Finset (Fin (2 * D.R.rS + D.R.k + 1)))
    (hgap : ∀ J : Finset (Fin (2 * D.R.rS + D.R.k + 1)), AllGaps (μ + epsI J) 2)
    (hL2 : ∀ J : Finset (Fin (2 * D.R.rS + D.R.k + 1)), IsHCParam (μ + epsI J) → ∀ (H : Type) [NormedAddCommGroup H]
      [InnerProductSpace ℂ H] [CompleteSpace H]
      (σ : Matrix (Fin (2 * D.R.rS + D.R.k + 1)) (Fin (2 * D.R.rS + D.R.k + 1)) ℂ → (H →L[ℂ] H)),
      IsDS (epsSH D.R) (μ + epsI J) σ → ∀ v w : H, IsKFin (epsSH D.R) σ v → IsKFin (epsSH D.R) σ w →
        MemLp (fun g : Formalism.REAL.UJ (epsSH D.R) => (frob (umat g) : ℂ) * coefOn σ v w g) 2 (Formalism.REAL.muG (epsSH D.R)))
    (hUq : ∃ hb : ℝ, GapAtLeast (epsSH D.R) (μ + epsI I) hb ∧ Formalism.MainNotions.GapDS.thrDS (epsSH D.R) < hb)
    {A A' : LocS W} (hA : GoodS D μ A) (hA' : GoodS D (μ + epsI I) A') :
    A'.deg / A.deg = fdegHC (μ + epsI I) / fdegHC μ := by
  obtain ⟨P, hDS, hf⟩ := deg_datum D hA
  obtain ⟨P', hDS', hf'⟩ := deg_datum D hA'
  have hv0 : A.v0 ≠ 0 := hA.2.2.2.2.2.1
  have hc : (0 : ℝ) < ((D.s.cdScale _ (epsSH D.R) : NNReal) : ℝ) := by exact_mod_cast D.s.cdScale_pos _ _
  have hd := formal_degree_pos D hA
  obtain ⟨H, i1, i2, i3, σ, v, hv, hDSe, hr⟩ := deg_chain D h18 h90 hA.1 hgap hL2 A.H _ hDS A.v0 hv0
    (by rw [hf _ hv0]; positivity) I hA'.1
  obtain ⟨hb, hgb, hthb⟩ := hUq
  obtain ⟨U, hUi⟩ := BridgeDS3.discrete_series_unique_gapped _ (epsSH D.R) (μ + epsI I) H A'.H σ _ hA'.1 hDSe hDS' hb hgb hthb
  have hUv : U v ≠ 0 := fun h0 => hv (U.map_eq_zero_iff.1 h0)
  rw [deg_fdegOf_equiv _ σ _ U hUi v, hf' _ hUv, hf _ hv0, mul_div_mul_left _ _ hc.ne'] at hr
  exact hr
end Formalism.MainNotions.S.Pv.DegI
