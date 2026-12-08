-- Prove2me | solution 1 for GlobalTheory.HeckeSplitGen.FinF.exists_finite_part_one_idele_split_congruence_quotient
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-08T02:39:15.679721+00:00
-- url     : https://prove2.me/submissions/e6cd2c51-76a5-4750-b61e-4df439509093

import Mathlib
import Definitions.hex_32.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitLocF
import Definitions.hex_64.hex_07.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsIsPrimeIdemOfComp
import Definitions.hex_e2.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsFinPartOneMulInvMemHeckeSplitCongruence
import Definitions.hex_24.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFinPartEqOneMulInvMemSplitCongruenceIdeles
import Theorems.hex_b9.hex_9c.Thm_GlobalTheory_HeckeSplitGen_FinF_ev_inc
import Theorems.hex_82.hex_57.Thm_GlobalTheory_HeckeSplitGen_FinF_exists_of_good
import Theorems.hex_33.hex_24.Thm_GlobalTheory_HeckeSplitGen_FinF_exists_not_fixed
import Theorems.hex_43.hex_81.Thm_Formalism_DivisionValues_ReductionFirst_cO_cO
import Theorems.hex_55.hex_c9.Thm_Formalism_DivisionValues_ValuationRepresentative_cO_cO
import Theorems.hex_bf.hex_f5.Thm_Formalism_L2_Pj_DatLin_exists_den
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_10.hex_e7.Thm_GlobalTheory_CMPrimeIdele_ev_mul
import Theorems.hex_ee.hex_21.Thm_GlobalTheory_CMPrimeIdele_exists_comp
import Theorems.hex_32.hex_b8.Thm_GlobalTheory_CMPrimeIdele_mem_cP
import Theorems.hex_08.hex_ce.Thm_GlobalTheory_HeckeSplitAll_Fin_approx_int
import Theorems.hex_77.hex_2f.Thm_GlobalTheory_HeckeSplitAll_Fin_ev_inc
import Theorems.hex_3b.hex_8c.Thm_GlobalTheory_HeckeSplitAll_Fin_exists_den
import Theorems.hex_40.hex_ca.Thm_GlobalTheory_HeckeSplitAll_Fin_exists_not_fixed
import Theorems.hex_35.hex_38.Thm_GlobalTheory_HeckeSplitAll_Fin_exists_of_good
import Theorems.hex_a9.hex_3d.Thm_GlobalTheory_HeckeSplitAll_Fin_mem_of_mul_mem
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
noncomputable section
open GlobalTheory GlobalTheory.HeckeSplitGen GlobalTheory.HeckeSplitGen.FinF
open NumberField IsDedekindDomain HeckeCharacterZeroLocus.ThmBIn GlobalTheory.CMPrimeIdele
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {Φ : AE F E →+* FiniteAdeleRing (𝓞 E) E}
namespace GlobalTheory.HeckeSplitGen.FinF
theorem _root_.solution (hσ : IsCMExt F E σ) {N : ℕ} (hN : 0 < N) (x : (AE F E)ˣ) :
    ∃ z : (AE F E)ˣ, finPart F E (z : AE F E) = 1 ∧ x * z⁻¹ ∈ grpHF σ N := by
  obtain ⟨Φ, hΦ⟩ := exists_comp F E
  obtain ⟨δ, hδ⟩ := exists_not_fixed hσ
  obtain ⟨m, hm, hm'⟩ := GlobalTheory.HeckeSplitAll.Fin.exists_den (Φ x)
  have hm0 : (m : E) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
  have hj : ∀ y : E, y ≠ 0 → ∃ u ∈ grpHF σ N, (u : AE F E) = incA F E y := fun y hy =>
    ⟨_, Subgroup.subset_closure (Or.inl (Or.inl ⟨Units.mk0 y hy, rfl⟩)), rfl⟩
  obtain ⟨a, ha, ha'⟩ := hj _ hm0
  have hx₁ : ∀ Q, Valued.v (Φ (a * x : (AE F E)ˣ) Q) ≤ 1 := fun Q => by
    rw [Units.val_mul, ha', ev_mul, ev_inc hΦ, map_natCast]
    exact hm' Q
  obtain ⟨y, hy, B, hB, hB1, hB2⟩ := GlobalTheory.HeckeSplitAll.Fin.approx_int
    ({ cO σ with invFun := cO σ, left_inv := fun t => cO_cO hσ t, right_inv := fun t => cO_cO hσ t } : 𝓞 E ≃+* 𝓞 E)
    (fun t => cO_cO hσ t) δ hδ N hN (Φ (a * x : (AE F E)ˣ))
    (Φ ((a * x)⁻¹ : (AE F E)ˣ)) (by rw [← map_mul, Units.mul_inv, map_one]) hx₁
  obtain ⟨b, hb, hb'⟩ := hj _ (inv_ne_zero hy)
  obtain ⟨z, hz, hz'⟩ := exists_of_good hσ hΦ hN hB
    (fun P hP h => hB1 P hP fun t ht => (mem_cP hσ P t).1 (h.symm ▸ ht)) (a * x * b) fun Q hQ => by
      rw [Units.val_mul, hb', ev_mul, ev_inc hΦ, map_inv₀]
      exact hB2 Q hQ
  exact ⟨z, hz, GlobalTheory.HeckeSplitAll.Fin.mem_of_mul_mem ha hb hz'⟩
end GlobalTheory.HeckeSplitGen.FinF
