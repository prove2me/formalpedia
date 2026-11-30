-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.EllipticFibrePrincipalData.im_mul_form_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T13:54:51.337757+00:00
-- url     : https://prove2.me/submissions/ec0f4629-ea88-449f-a5bb-fa176a9a26d8

import Mathlib
import Definitions.hex_24.hex_f4.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_IsDiffOf
import Definitions.hex_31.hex_f5.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_EllipticFibrePrincipalData
import Theorems.hex_1f.hex_96.Thm_GlobalTheory_PureType_form_w0_ne_zero
import Theorems.hex_80.hex_28.Thm_GlobalTheory_PureType_period_w0_smul
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open scoped CategoryTheory.Obj UpperHalfPlane
open GlobalTheory.CM
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.EllipticFibrePrincipalData
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
variable {K : Type} [Field K] [NumberField K]
namespace GlobalTheory.IndefiniteRowSideFullHecke.EllipticFibrePrincipalData
theorem _root_.solution {D : Datum H} {g : ℕ} {ty : Fin g → (E →+* ℂ)} {Pe : D.La →+ (Fin g → ℂ)}
    (hP : IsPeriod D ty Pe) {ρ : ℂ} (hρ : ρ ^ 2 = -(H.d : ℂ)) {a : D.La} (ha : a ∈ PureType.lat hP ρ) (h0 : a ≠ 0) :
    0 < ρ.im * D.EF (H.w0 • a) a := by
  have hne := PureType.form_w0_ne_zero hP hρ ha h0
  obtain ⟨Hm, -, hpos, hE⟩ := hP.2.2.2.2
  have hz : Pe a ≠ 0 := fun h => h0 (hP.2.1 (h.trans (map_zero Pe).symm))
  have h1 := hE (H.w0 • a) a
  have h2 := hE a a
  rw [D.alt] at h2
  have h3 : hermForm Hm (Pe (H.w0 • a)) (Pe a) = ((1 + ρ) / 2) * hermForm Hm (Pe a) (Pe a) := by
    rw [PureType.period_w0_smul hP ha, hermForm, hermForm, smul_dotProduct, smul_eq_mul]
  have h4 : ((1 + ρ) / 2).im = ρ.im / 2 := by simp
  rw [h3, Complex.mul_im, h2, h4, Int.cast_zero, mul_zero, zero_add] at h1
  have h5 := hpos _ hz
  have h6 : ρ.im ≠ 0 := fun h => hne (by rw [h] at h1; exact_mod_cast (by simpa using h1.symm))
  rw [← h1]
  have := mul_self_pos.2 h6
  nlinarith [mul_pos this h5]
end GlobalTheory.IndefiniteRowSideFullHecke.EllipticFibrePrincipalData
