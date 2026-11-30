-- Prove2me | solution 1 for LateralTheory.E.CechLevelsPf.qm_integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T19:59:03.859647+00:00
-- url     : https://prove2.me/submissions/624f26a1-2aad-4b97-88a9-ecdfe6fcc1c7

import Definitions.hex_8f.hex_d4.Def_Development_EtaleCohomology_EtaleSheaves_EtaleDegreeZeroCohomologyEquivLocallyConstantFun
import Mathlib.RingTheory.Spectrum.Prime.RingHom
import Definitions.hex_dc.hex_46.Def_Development_EtaleCohomology_EtaleSheaves_CechLevels
import Theorems.hex_cd.hex_bd.Thm_LateralTheory_E_CechLevelsPf_qm_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.CechLevelsPf
open PrimeSpectrum
namespace LateralTheory.E.CechLevelsPf
theorem _root_.solution {A A' : Type} [CommRing A] [CommRing A'] (φ : A →+* A') (I : Ideal A) (h : φ.IsIntegral) :
    (Ideal.quotientMap (I.map φ) φ Ideal.le_comap_map).IsIntegral := by
  apply RingHom.IsIntegral.tower_top (Ideal.Quotient.mk I)
  rw [qm_comp]
  exact RingHom.IsIntegral.trans _ _ h (RingHom.isIntegral_of_surjective _ Ideal.Quotient.mk_surjective)
end LateralTheory.E.CechLevelsPf
