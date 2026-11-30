-- Prove2me | solution 1 for GroundTheory.LocalField.FormalGroup.isTwistedLift_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T10:46:27.18225+00:00
-- url     : https://prove2.me/submissions/527561d9-413a-41d7-9d16-1004b3876dca

import Mathlib
import Definitions.hex_bf.hex_ba.Def_GroundTheory_LocalFields_FormalGroups_FrobeniusTwist
import Definitions.hex_52.hex_7c.Def_GroundTheory_LocalFields_FormalGroups_TwistedLift
import Definitions.hex_01.hex_00.Def_GroundTheory_LocalFields_FormalGroups_OverUnramified
import Theorems.hex_dd.hex_55.Thm_GroundTheory_LocalField_FormalGroup_bijective_twistOp
import Theorems.hex_d2.hex_33.Thm_GroundTheory_LocalField_FormalGroup_dvd_coeff_twistedDefect
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map
import Theorems.hex_26.hex_35.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_unique
import Theorems.hex_6b.hex_ff.Thm_GroundTheory_LocalField_FormalGroup_irreducible_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.LocalField GroundTheory.LocalField.FormalGroup
open MvPowerSeries IsLocalRing
variable {A B : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [Finite (ResidueField A)]
  [CommRing B] [IsDomain B] [IsDiscreteValuationRing B] [Algebra A B]
  [IsAlgClosed (ResidueField B)] [IsAdicComplete (maximalIdeal B) B]
  (hunr : (maximalIdeal A).map (algebraMap A B) = maximalIdeal B)
  (σ : B →ₐ[A] B)
  (hσ : ∀ x : B, residue B (σ x) = residue B x ^ Nat.card (ResidueField A))
  {π : A} (hπ : Irreducible π) (u : Aˣ) {f g : PowerSeries A}
  (hf : IsLubinTateSeries π f) (hg : IsLubinTateSeries (u * π) g)
include hunr hσ hπ hf hg
omit [IsAlgClosed (ResidueField B)]
namespace GroundTheory.LocalField.FormalGroup
theorem _root_.solution {ι : Type*} [Finite ι] {ℓ φ ψ : MvPowerSeries ι B}
    (hφ : IsTwistedLift (σ : B →+* B) (PowerSeries.map (algebraMap A B) g)
      (PowerSeries.map (algebraMap A B) f) ℓ φ)
    (hψ : IsTwistedLift (σ : B →+* B) (PowerSeries.map (algebraMap A B) g)
      (PowerSeries.map (algebraMap A B) f) ℓ ψ) : φ = ψ := by
  have hπB := irreducible_algebraMap hunr hπ
  refine hφ.unique (σ : B →+* B) (u := algebraMap A B u) (π := algebraMap A B π)
    (by rw [powerSeries_constantCoeff_map, hf.constantCoeff_eq_zero, map_zero])
    (by rw [PowerSeries.coeff_map, hf.coeff_one])
    (by rw [powerSeries_constantCoeff_map, hg.constantCoeff_eq_zero, map_zero])
    (by rw [PowerSeries.coeff_map, hg.coeff_one, map_mul])
    (fun x hx => (mul_eq_zero.1 hx).resolve_left hπB.ne_zero)
    (fun d hd => bijective_twistOp σ hπB (u.isUnit.map (algebraMap A B)) hd)
    (fun φ e => dvd_coeff_twistedDefect σ hunr hσ hπB hf hg φ e) hψ
end GroundTheory.LocalField.FormalGroup
