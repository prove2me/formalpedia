-- Prove2me | solution 1 for GroundTheory.LocalField.FormalGroup.exists_isTwistedLift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T10:46:22.108326+00:00
-- url     : https://prove2.me/submissions/1a3ed37b-945d-4e50-8d24-c46f311ef132

import Mathlib
import Definitions.hex_bf.hex_ba.Def_GroundTheory_LocalFields_FormalGroups_FrobeniusTwist
import Definitions.hex_52.hex_7c.Def_GroundTheory_LocalFields_FormalGroups_TwistedLift
import Definitions.hex_01.hex_00.Def_GroundTheory_LocalFields_FormalGroups_OverUnramified
import Theorems.hex_68.hex_6b.Thm_GroundTheory_LocalField_FormalGroup_coeff_one_C_mul_X
import Theorems.hex_dd.hex_55.Thm_GroundTheory_LocalField_FormalGroup_bijective_twistOp
import Theorems.hex_d2.hex_33.Thm_GroundTheory_LocalField_FormalGroup_dvd_coeff_twistedDefect
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map
import Theorems.hex_fc.hex_08.Thm_GroundTheory_LocalField_FormalGroup_Iso_ofIsUnit_hom
import Theorems.hex_a7.hex_37.Thm_GroundTheory_LocalField_FormalGroup_constantCoeff_eq_zero_of_two_le_order_sub
import Theorems.hex_86.hex_b3.Thm_GroundTheory_LocalField_FormalGroup_existsUnique_twisted
import Theorems.hex_6b.hex_ff.Thm_GroundTheory_LocalField_FormalGroup_irreducible_algebraMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
attribute [local simp] GroundTheory.LocalField.FormalGroup.Iso.ofIsUnit_hom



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
theorem _root_.solution {ε : B} (hε : σ ε = algebraMap A B u * ε) :
    ∃ θ : PowerSeries B, IsTwistedLift (σ : B →+* B) (PowerSeries.map (algebraMap A B) g)
      (PowerSeries.map (algebraMap A B) f) (PowerSeries.C ε * PowerSeries.X) θ := by
  have hπB := irreducible_algebraMap hunr hπ
  have hσc : ∀ x, (σ : B →+* B) x = σ x := fun _ => rfl
  have hℓ0 : constantCoeff (PowerSeries.C ε * PowerSeries.X : MvPowerSeries Unit B) = 0 := by
    change PowerSeries.constantCoeff (PowerSeries.C ε * PowerSeries.X) = 0
    simp
  obtain ⟨θ, ⟨h2, he⟩, -⟩ := existsUnique_twisted (σ : B →+* B) (ι := Unit)
    (u := algebraMap A B u) (π := algebraMap A B π)
    (by rw [powerSeries_constantCoeff_map, hf.constantCoeff_eq_zero, map_zero])
    (by rw [PowerSeries.coeff_map, hf.coeff_one])
    (by rw [powerSeries_constantCoeff_map, hg.constantCoeff_eq_zero, map_zero])
    (by rw [PowerSeries.coeff_map, hg.coeff_one, map_mul])
    (fun x hx => (mul_eq_zero.1 hx).resolve_left hπB.ne_zero)
    (fun d hd => bijective_twistOp σ hπB (u.isUnit.map (algebraMap A B)) hd)
    (fun φ e => dvd_coeff_twistedDefect σ hunr hσ hπB hf hg φ e) hℓ0 (fun e he => by
      have hd' : e = Finsupp.single () (e ()) := by ext; simp
      rw [hd', Finsupp.degree_single] at he
      rw [hd', he]
      change algebraMap A B u * algebraMap A B π * PowerSeries.coeff 1
          (PowerSeries.C ε * PowerSeries.X) =
        algebraMap A B π * σ (PowerSeries.coeff 1 (PowerSeries.C ε * PowerSeries.X))
      rw [coeff_one_C_mul_X, hε]
      ring)
  have h2' : (2 : ℕ∞) ≤ order ((PowerSeries.C ε * PowerSeries.X : MvPowerSeries Unit B) - θ) := by
    rw [← neg_sub, order_neg]
    exact h2
  exact ⟨θ, constantCoeff_eq_zero_of_two_le_order_sub h2' hℓ0, h2, he⟩
end GroundTheory.LocalField.FormalGroup
