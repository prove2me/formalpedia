-- Prove2me | solution 1 for GlobalTheory.HeckeSplitAll.Fin.exists_finPart_eq_one_mul_inv_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-08T01:05:11.08119+00:00
-- url     : https://prove2.me/submissions/1610eedc-9e2a-46ea-af10-bae9aa62a8cf

import Mathlib
import Definitions.hex_e4.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitLoc
import Definitions.hex_8c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotents
import Definitions.hex_d3.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FiniteAdeleStrongApproximationModNat
import Definitions.hex_e2.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsFinPartOneMulInvMemHeckeSplitCongruence
import Theorems.hex_3b.hex_8c.Thm_GlobalTheory_HeckeSplitAll_Fin_exists_den
import Theorems.hex_08.hex_ce.Thm_GlobalTheory_HeckeSplitAll_Fin_approx_int
import Theorems.hex_77.hex_2f.Thm_GlobalTheory_HeckeSplitAll_Fin_ev_inc
import Theorems.hex_35.hex_38.Thm_GlobalTheory_HeckeSplitAll_Fin_exists_of_good
import Theorems.hex_40.hex_ca.Thm_GlobalTheory_HeckeSplitAll_Fin_exists_not_fixed
import Theorems.hex_a9.hex_3d.Thm_GlobalTheory_HeckeSplitAll_Fin_mem_of_mul_mem
import Theorems.hex_43.hex_81.Thm_Formalism_DivisionValues_ReductionFirst_cO_cO
import Theorems.hex_55.hex_c9.Thm_Formalism_DivisionValues_ValuationRepresentative_cO_cO
import Theorems.hex_bf.hex_f5.Thm_Formalism_L2_Pj_DatLin_exists_den
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_29.hex_81.Thm_GlobalTheory_HermDen_exists_den
import Theorems.hex_40.hex_89.Thm_GlobalTheory_IdemSupport_cO_cO
import Theorems.hex_17.hex_38.Thm_GlobalTheory_IdemSupport_ev_mul
import Theorems.hex_68.hex_b0.Thm_GlobalTheory_IdemSupport_exists_comp
import Theorems.hex_ec.hex_24.Thm_GlobalTheory_IdemSupport_mem_cP
import Theorems.hex_7c.hex_77.Thm_GlobalTheory_VolHeckeCompare_exists_not_fixed
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_d9.hex_a5.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_comp
import Theorems.hex_24.hex_a2.Thm_ReciprocityTheory_Gal_exists_den


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Unf
noncomputable section
open GlobalTheory GlobalTheory.HeckeSplitAll GlobalTheory.HeckeSplitAll.Fin
open GlobalTheory.IdemSupport
variable {D : D7} {Φ : AE D →+* FiniteAdeleRing (𝓞 D.host.E) D.host.E}
namespace GlobalTheory.HeckeSplitAll.Fin
theorem _root_.solution : ∀ (D : D7) (N : ℕ), 0 < N → ∀ x : (AE D)ˣ, ∃ z : (AE D)ˣ, finPart D (z : AE D) = 1 ∧ x * z⁻¹ ∈ GlobalTheory.HeckeSplitAll.grpH D N := by
  intro D N hN x
  obtain ⟨Φ, hΦ⟩ := exists_comp D
  obtain ⟨δ, hδ⟩ := exists_not_fixed D
  obtain ⟨m, hm, hm'⟩ := exists_den (Φ x)
  have hm0 : (m : D.host.E) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
  have hj : ∀ y : D.host.E, y ≠ 0 → ∃ u ∈ grpH D N, (u : AE D) = incA D y := fun y hy =>
    ⟨_, Subgroup.subset_closure (Or.inl (Or.inl ⟨Units.mk0 y hy, rfl⟩)), rfl⟩
  obtain ⟨a, ha, ha'⟩ := hj _ hm0
  have hx₁ : ∀ Q, Valued.v (Φ (a * x : (AE D)ˣ) Q) ≤ 1 := fun Q => by
    rw [Units.val_mul, ha', ev_mul, ev_inc hΦ, map_natCast]
    exact hm' Q
  obtain ⟨y, hy, B, hB, hB1, hB2⟩ := approx_int (cO D) cO_cO δ hδ N hN (Φ (a * x : (AE D)ˣ))
    (Φ ((a * x)⁻¹ : (AE D)ˣ)) (by rw [← map_mul, Units.mul_inv, map_one]) hx₁
  obtain ⟨b, hb, hb'⟩ := hj _ (inv_ne_zero hy)
  obtain ⟨z, hz, hz'⟩ := exists_of_good hΦ hN hB
    (fun P hP h => hB1 P hP fun t ht => (mem_cP P t).1 (h.symm ▸ ht)) (a * x * b) fun Q hQ => by
      rw [Units.val_mul, hb', ev_mul, ev_inc hΦ, map_inv₀]
      exact hB2 Q hQ
  exact ⟨z, hz, mem_of_mul_mem ha hb hz'⟩
end GlobalTheory.HeckeSplitAll.Fin
