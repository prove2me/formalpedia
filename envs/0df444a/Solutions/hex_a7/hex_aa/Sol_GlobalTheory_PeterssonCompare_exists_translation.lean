-- Prove2me | solution 1 for GlobalTheory.PeterssonCompare.exists_translation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T10:07:23.333989+00:00
-- url     : https://prove2.me/submissions/8a65d2ae-6c62-427d-8bc0-ce04e325aa76

import Mathlib
import Definitions.hex_8a.hex_7f.Def_Formalism_LocalToGlobal_ProjectiveLattices_NormsFree
import Definitions.hex_c3.hex_78.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_OrthonormalFlagTranslateHolds
import Definitions.hex_d0.hex_07.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FourierCoefficientDomain
import Definitions.hex_59.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_MajLactRmul
import Definitions.hex_a0.hex_d3.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_UnitaryHaarVolume
import Definitions.hex_aa.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsProbabilityMeasureAutQuotientNormalized
import Theorems.hex_19.hex_65.Thm_GlobalTheory_PeterssonCompare_det_baseFr
import Theorems.hex_55.hex_8f.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnitaryHaarVolume_baseFr_mem
import Theorems.hex_8a.hex_80.Thm_GlobalTheory_MajInv_gram_lact
import Theorems.hex_9b.hex_98.Thm_ReciprocityTheory_ChartRestriction_G_FD_FrameDegreeData_gram_mul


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
open GlobalTheory GlobalTheory.PeterssonCompare
open MeasureTheory NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.L2.PjFree
open GlobalTheory.IndefiniteRowSideFullHecke.UnitaryHaarVolume
open scoped ENNReal
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
variable {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H} {l : Level H} {Xo : Moduli Dw l} {c : Coeff l}
variable (X : Data E r)
namespace GlobalTheory.PeterssonCompare
theorem _root_.solution {γ : GL (Fin r) E} (hγ : γ ∈ X.Γ) : ∃ s, lact γ (baseFr X) = frameOf X s := by
  have key : ∀ τ : X.Ψ, ∃ u : Upq r X.p0, mat (lact γ (baseFr X)) τ =
      mat (baseFr X) τ * ((u : GL (Fin r) ℂ) : Matrix (Fin r) (Fin r) ℂ) := by
    intro τ
    have hb := det_baseFr X τ
    have hd : ((mat (baseFr X) τ)⁻¹ * mat (lact γ (baseFr X)) τ).det ≠ 0 := by
      have e : mat (lact γ (baseFr X)) τ = τ.1.mapMatrix (γ : Matrix (Fin r) (Fin r) E) * mat (baseFr X) τ := rfl
      rw [e, Matrix.det_mul, Matrix.det_mul, ← RingHom.map_det, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
      exact mul_ne_zero (inv_ne_zero hb) (mul_ne_zero ((map_ne_zero _).2 γ.det_ne_zero) hb)
    have e : mat (lact γ (baseFr X)) τ = mat (baseFr X) τ * ((mat (baseFr X) τ)⁻¹ * mat (lact γ (baseFr X)) τ) :=
      (Matrix.mul_nonsing_inv_cancel_left _ _ hb.isUnit).symm
    refine ⟨⟨Matrix.GeneralLinearGroup.mkOfDetNeZero _ hd, ?_⟩, e⟩
    have h1 := MajInv.gram_lact X (X.Γ_stab γ hγ) (baseFr X) τ
    rw [e, FrameDegreeData.gram_mul, baseFr_mem X τ] at h1
    exact h1
  choose s hs using key
  exact ⟨s, funext hs⟩
end GlobalTheory.PeterssonCompare
