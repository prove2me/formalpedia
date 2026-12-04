-- Prove2me | solution 1 for GlobalTheory.GaugeBoundedDenom.exists_canonGauge_nabVal_bounded_denom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T18:34:29.290171+00:00
-- url     : https://prove2.me/submissions/e69c9da6-7370-4ffc-9894-1e7dc77ddd3e

import Mathlib
import Definitions.hex_02.hex_f8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_ChartChg
import Definitions.hex_55.hex_6e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_SigCancel
import Definitions.hex_d9.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CanonGaugeDmonOfHLIntegral
import Definitions.hex_6d.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BilinPartCanonGaugeCongr
import Definitions.hex_10.hex_72.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsSymmBalancedCongrOfSeparability
import Definitions.hex_51.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsSepDiscr
import Definitions.hex_e8.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BilinearLogFormEvalZeroRightEqZero
import Definitions.hex_cd.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCanonGaugeNabValBoundedDenom
import Theorems.hex_08.hex_39.Thm_GlobalTheory_GaugeBoundedDenom_exists_symm_balanced
import Theorems.hex_ac.hex_43.Thm_GlobalTheory_GaugeBoundedDenom_pow_mul_nabVal_mem
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_fe.hex_eb.Thm_GlobalTheory_GaugeShift_canon_sub_bilin
import Theorems.hex_1a.hex_8b.Thm_GlobalTheory_bilinPart_canonGauge_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPowerSeries NumberField TensorProduct Matrix
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ ReciprocityTheory.ChartRestriction.G.TB ReciprocityTheory.ChartRestriction.G.TB.WickVanishing
open GlobalTheory.QuadDeriv GlobalTheory.GaugeInt
open GlobalTheory GlobalTheory.GaugeBoundedDenom
namespace GlobalTheory.GaugeBoundedDenom
theorem _root_.solution :
    ∀ (V k : Type) [CommRing V] [CommRing k] [Algebra ℚ k] [Algebra V k] (E : Type) [Field E] [NumberField E] [StarRing (𝓞 E)] (d : ℕ) (B : FB V d (𝓞 E)) (h : PS k 2 d), B.IsCanonGauge k h → ∃ h' : PS k 2 d, B.IsCanonGauge k h' ∧ ∀ (w0 : 𝓞 E) (m : ℕ) (f : PS V 1 d) (ι : Type) [Fintype ι] (u : ι → Fin d → V) (α : ι →₀ ℕ), ((2 * NumberField.discr E : ℤ) : k) ^ α.degree * B.nabVal k h' w0 m (FB.toK k f) (fun l i => algebraMap V k (u l i)) (MvPolynomial.monomial α 1) ∈ (algebraMap V k).range := by
  intro V k _ _ _ _ E _ _ _ d B h hc
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := GlobalTheory.bilinPart_canonGauge_congr V d (𝓞 E) k B h hc
  let A : 𝓞 E →+* Matrix (Fin d) (Fin d) k :=
    { toFun := dAct k B
      map_one' := c4
      map_mul' := c6
      map_add' := c5
      map_zero' := by
        have e := c5 0 0
        rw [add_zero] at e
        exact left_eq_add.1 e }
  obtain ⟨β, b1, b2, b3⟩ := exists_symm_balanced (algebraMap V k).range E A c3 (bilinPart k h) c1 c2
  obtain ⟨h', hc', e⟩ := GlobalTheory.GaugeShift.canon_sub_bilin V d (𝓞 E) k B h hc β b1 b2
  exact ⟨h', hc', fun w0 m f ι _ u α =>
    pow_mul_nabVal_mem k B h' hc' _ (intCast_mem _ _) (e ▸ b3) w0 m f ι u α⟩
end GlobalTheory.GaugeBoundedDenom
