-- Prove2me | solution 1 for LateralTheory.E.SHAlgSecPf.SHAlgSec_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T15:40:22.103412+00:00
-- url     : https://prove2.me/submissions/a37310f4-82da-4b10-9d8b-e09a7fd2c2d2

import Definitions.hex_d7.hex_9f.Def_Development_EtaleCohomology_EtaleSheaves_SHSectionPf
import Definitions.hex_56.hex_83.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsDiscreteValuationRingOfMaximalIdealEqSpa
import Definitions.hex_2c.hex_7a.Def_Development_EtaleCohomology_EtaleSheaves_SHAlgSecPf
import Theorems.hex_e7.hex_2d.Thm_LateralTheory_E_SHAlgSecPf_retract_alg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits IsLocalRing
open LateralTheory LateralTheory.E LateralTheory.E.SHAlgSecPf
namespace LateralTheory.E.SHAlgSecPf
theorem _root_.solution : LateralTheory.E.SHSectionPf.SHAlgSec := by
  intro A R f hA hf hQ
  obtain ⟨hH, hS⟩ := hA
  let := f.hom.toAlgebra
  have : Algebra.Etale A R := (RingHom.etale_algebraMap).mp hf
  obtain ⟨Q, hQp, hQm⟩ := hQ
  obtain ⟨σ⟩ := retract_alg (A := A) (R := R) Q hQm
  refine ⟨CommRingCat.ofHom σ.toRingHom, ?_⟩
  ext a
  exact σ.commutes a
end LateralTheory.E.SHAlgSecPf
