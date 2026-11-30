-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.EtaleWeightGaps.deepFinalP_adm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T10:05:50.185247+00:00
-- url     : https://prove2.me/submissions/a607309a-f90f-4036-8bb9-c84b55132f12

import Definitions.hex_2e.hex_75.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_GlobalFamilyData
import Definitions.hex_a2.hex_4d.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_VanishingOrderLeWeightSize
import Theorems.hex_38.hex_ec.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_deepFinalP
import Theorems.hex_88.hex_c7.Thm_Formalism_MainNotions_WeightFamilies_Wt_one_le_size


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module Formalism.MainNotions.Gaps.SizeBoundsAlt
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ}
namespace Formalism.MainNotions.Gaps.EtaleWeightGaps
theorem _root_.solution (large₂ : SizeData₂ D) (X : PJ D B P j) (h1 : 1 ≤ j) (h2 : j ≤ D.R.m)
    (ka wL w0 : WeightFamilies.Wt D j) (a0 : ℕ) (hwt : wtIter wadd wL w0 a0 = ka) {N ρ : ℕ}
    (w : Fin N → B.Cusp j wL) (hw : ∀ k, w k ∈ B.Mlat j wL) (th : Fin ρ → B.Cusp j w0)
    (hthM : ∀ k, th k ∈ B.Mlat j w0) (al : Fin ρ → Fin (WeightFamilies.dimY D j) → ℕ) (hal : ∀ k, ∑ i, al k i = a0)
    (z : Fin ρ → ((Fin (WeightFamilies.dimY D j + 1) × Fin N) →₀ ℕ) →₀ B.Cusp j ka)
    (hz : ∀ k β, X.inc ka (z k β) = (zPoly X w (al k) (th k)).coeff β)
    (hW : ∃ φ : Fin ρ → B.Cusp j ka →ₗ[B.KO] B.KO, detPoly φ z ≠ 0)
    (hlat : WeightAlgebra.adm1 B) {dH : ℕ} (Hm : Herm (fun σ => B.l2NormAlt j ka σ) dH) (hconj : Hm.Conj)
    (hSM : SubMul X) (tableDegreeThreeBase CG AG : ℝ)
    (hLAM : ∀ F : B.Cusp j ka, F ∈ B.Mlat j ka → F ≠ 0 → -(tableDegreeThreeBase * ka.size) ≤ WeightFamilies.meanLogSup B F)
    (hS2 : WeightFamilies.adm2 large₂ B CG AG)
    (G Prw Pd : ℝ) (hPrw : 0 ≤ Prw)
    (mx : (B.KO →+* ℂ) → ℝ) (hmx : ∀ σ k, Real.log (B.supN j wL σ (w k)) ≤ mx σ)
    (hmxm : (∑ σ, mx σ) / (Fintype.card (B.KO →+* ℂ) : ℝ) ≤ G * wL.size)
    (hth : ∀ k, WeightFamilies.meanLogSup B (th k) ≤ G * w0.size)
    (ha : (a0 : ℝ) ≤ ka.size) (hrw : Real.log N ≤ Prw * (wL.size - 1))
    (hd : Real.log (finrank B.KO (B.Cusp j ka) : ℝ) ≤ Pd)
    (hPd : WeightFamilies.PPv D large₂ CG AG * (1 + Real.log ka.size) ≤ Pd) (hO : OPO large₂ B) :
    Summable (fun la => (gaussC (B.Mlat j ka) z la : ℝ) * X.lN la) ∧
      ∑' la, (gaussC (B.Mlat j ka) z la : ℝ) * X.lN la ≤
        ρ * ((2 * max G 0 + Prw + tableDegreeThreeBase + (3 / 2) * (Pd + PO D large₂)) * ka.size) := by
  have hsz : ∀ w' : WeightFamilies.Wt D j, G * w'.size ≤ max G 0 * w'.size := fun w' =>
    mul_le_mul_of_nonneg_right (le_max_left _ _) (zero_le_one.trans (WeightFamilies.Wt.one_le_size w'))
  exact deepFinalP large₂ X h1 h2 ka wL w0 a0 hwt w hw th hthM al hal z hz hW hlat Hm hconj hSM tableDegreeThreeBase hLAM
    (max G 0) Prw Pd
    (fun σ F => (hS2 j h1 h2 ka F σ).trans
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hPd) (sq_nonneg _)))
    (le_max_right _ _) hPrw mx
    (fun σ k => (Real.le_exp_log _).trans (Real.exp_le_exp.mpr (hmx σ k)))
    (hmxm.trans (hsz wL)) (fun k => (hth k).trans (hsz w0)) ha hrw hd hO
end Formalism.MainNotions.Gaps.EtaleWeightGaps
