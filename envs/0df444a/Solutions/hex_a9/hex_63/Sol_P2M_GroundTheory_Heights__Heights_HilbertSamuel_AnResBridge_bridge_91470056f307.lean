-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_AnResBridge_bridge_91470056f307
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:39:16.227755+00:00
-- url     : https://prove2.me/submissions/2e97b047-4252-4e32-bdad-a8412c46cbca

import Mathlib
import Definitions.hex_0f.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeA
import Definitions.hex_22.hex_a1.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_AnResBridgeSheet
import Definitions.hex_e9.hex_74.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_AnResBridgeIntegrable
import Definitions.hex_fa.hex_92.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_AnResBridgeNull
import Definitions.hex_f6.hex_02.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_AnResBridge
import Theorems.hex_05.hex_6d.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_AnResBridge_brBad_null_72b9f3abaf19
import Theorems.hex_7b.hex_ad.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_AnResBridge_potOf_isPotential_888c95c78c24
import Theorems.hex_56.hex_8b.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_AnResBridge_brIntegrable_01dbd736d7c8
import Theorems.hex_4b.hex_e3.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_AnResBridge_brFibreSum_ae_e9306fa5e0f4
import Theorems.hex_67.hex_06.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_AnResBridge_brFib_finite_69ce76d0caf6
import Theorems.hex_15.hex_73.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_AnResBridge_brGood_44a36348fdd7
import Theorems.hex_ce.hex_36.Thm_ReciprocityTheory_ChartRestriction_G_Geo_brBad_null
import Theorems.hex_6d.hex_27.Thm_ReciprocityTheory_ChartRestriction_G_Geo_brFib_finite
import Theorems.hex_4f.hex_97.Thm_ReciprocityTheory_ChartRestriction_G_Geo_brFibreSum_ae
import Theorems.hex_1b.hex_fa.Thm_ReciprocityTheory_ChartRestriction_G_Geo_brGood
import Theorems.hex_3f.hex_d1.Thm_ReciprocityTheory_ChartRestriction_G_Geo_brIntegrable
import Theorems.hex_43.hex_1e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_potOf_isPotential
import Theorems.hex_4b.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_pushForward_null


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel GroundTheory.Heights₂.Heights.HilbertSamuel.AnResBridge
open ReciprocityTheory.ChartRestriction.G.Geo MvPolynomial MeasureTheory ReciprocityTheory.AnForm.M
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.AnResBridge
theorem _root_.solution {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {P J : Ideal (MRing ι)} {e : ℕ}
    (R : AnRes P J e) (Ψ : (((k : K) → ι k) → ℂ) →ₗ[ℂ] (Fin (e + 1) → ℂ))
    (L : Fin e → HermLine ι) (A : HermLine ι) (s : MRing ι)
    (hP : IsArithVar P (e + 1)) (hΨ : IsGoodProj P Ψ) (hL : ∀ j, IsSmoothHerm (L j)) (hA : IsSmoothHerm A)
    (hs : IsSectionOn P A s) :
    ptsIntegralAt P Ψ (pot L) (logNorm A s) =
      mInt R.A (fun j => potOf R (L j)) (fun x => logNorm A s (R.lift x x)) := by
  rw [pushForward_null R.A (fun j => potOf R (L j)) (fun j => potOf_isPotential R (L j) (hL j))
    (brQ R Ψ) (brBad R Ψ) (brBad_null R Ψ hP hΨ) (brGood R Ψ) (brFib_finite R Ψ hP hΨ) _
    (brIntegrable R L A s hP hL hA hs)]
  exact integral_congr_ae (brFibreSum_ae R Ψ L A s hP hΨ hL hA hs)
end GroundTheory.Heights₂.Heights.HilbertSamuel.AnResBridge
