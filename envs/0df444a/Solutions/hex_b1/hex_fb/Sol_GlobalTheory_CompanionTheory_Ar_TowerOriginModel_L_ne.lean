-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.TowerOriginModel.L_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:58:10.452789+00:00
-- url     : https://prove2.me/submissions/0b16b2c8-ad5b-4807-8828-484dd8fedaea

import Mathlib
import Definitions.hex_db.hex_23.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_TowerOrigin
import Definitions.hex_21.hex_f6.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BadExists
import Theorems.hex_f5.hex_98.Thm_GlobalTheory_CompanionTheory_Ar_TowerOriginModel_chi_odd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.TowerOriginModel
open AlgebraicGeometry CategoryTheory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Tor.Level H}
  {Xo : Moduli D l} {c : Coeff l}
namespace GlobalTheory.CompanionTheory.Ar.TowerOriginModel
theorem _root_.solution (H : Host E) :
    haveI : Fact H.d.Prime := ⟨H.d_prime⟩
    DirichletCharacter.LFunction
      ((quadraticChar (ZMod H.d)).ringHomComp (Int.castRingHom ℂ) : DirichletCharacter ℂ H.d) 1 ≠ 0 := by
  haveI : Fact H.d.Prime := ⟨H.d_prime⟩
  haveI : NeZero H.d := ⟨H.d_prime.ne_zero⟩
  apply DirichletCharacter.LFunction_apply_one_ne_zero
  intro h
  have h1 := chi_odd (E := E) H
  rw [h, MulChar.one_apply isUnit_one.neg] at h1
  norm_num at h1
end GlobalTheory.CompanionTheory.Ar.TowerOriginModel
