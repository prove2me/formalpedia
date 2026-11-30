-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot33.SlopeTestRemainingChoices.ram_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T13:25:23.687034+00:00
-- url     : https://prove2.me/submissions/7880b0be-4606-48d2-9e37-64395829e722

import Mathlib
import Definitions.hex_96.hex_a2.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_NoThreeConsecutiveThickPlaces
import Definitions.hex_19.hex_58.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_HostFacts
import Definitions.hex_26.hex_b2.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_PointsPropertyOfD7
import Theorems.hex_04.hex_ca.Thm_Formalism_MainNotions_UnusedSlot33_SlopeTestRemainingChoices_span_prime
import Theorems.hex_e6.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_frob
import Theorems.hex_9e.hex_0d.Thm_Formalism_FrobeniusOrbits_SplitK_span_prime
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_1b.hex_94.Thm_Formalism_HC_HostRaw_coprime_QSd_q
import Theorems.hex_b7.hex_42.Thm_Formalism_HC_HostRaw_dvd_condN_iff
import Theorems.hex_d6.hex_c4.Thm_Formalism_HC_HostRaw_q_dvd_condN
import Theorems.hex_98.hex_88.Thm_Formalism_HC_HostRaw_q_mod_four
import Theorems.hex_4b.hex_5d.Thm_Formalism_HC_HostRaw_val_unitOfCoprime
import Theorems.hex_83.hex_7b.Thm_Formalism_HC_jacobi_congr
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus


section
noncomputable section
namespace Formalism.MainNotions.UnusedSlot33
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory Formalism.TwoAdicCyclotomicDecomposition Ideal
open scoped Pointwise
open Formalism.MainNotions.UnusedSlot33.SlopeTestRemainingChoices
namespace SlopeTestRemainingChoices
private theorem ram_of_unit (D : D7) (p : ℕ) (hp : p.Prime) (hN : p ∣ D.host.condN)
    (P : Ideal (𝓞 D.host.E)) [P.IsPrime] [P.LiesOver (span {(p : ℤ)})]
    (u : (ZMod D.host.condN)ˣ) (hu : (u : ZMod D.host.condN).val ≡ 1 [MOD D.host.condN / p])
    (hu1 : D.host.art u ≠ 1) :
    ∃ σ : D.host.E ≃ₐ[ℚ] D.host.E, σ ≠ 1 ∧ ∀ x : 𝓞 D.host.E, σ • x - x ∈ P := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hu' : (u : ZMod D.host.condN).val ≡ 1 [MOD ordCompl[p] D.host.condN] := by
    by_cases hN0 : D.host.condN = 0
    · have h0 : ordCompl[p] D.host.condN = D.host.condN / p := by
        rw [hN0]
        simp
      rw [h0]
      exact hu
    · apply Nat.ModEq.of_dvd _ hu
      apply Nat.dvd_div_of_mul_dvd
      have hk : 1 ≤ D.host.condN.factorization p := hp.factorization_pos_of_dvd hN0 hN
      have hsplit := Nat.ordProj_mul_ordCompl_eq_self D.host.condN p
      conv_rhs => rw [← hsplit]
      exact Nat.mul_dvd_mul_right (dvd_pow_self p (by omega : D.host.condN.factorization p ≠ 0)) _
  refine ⟨D.host.gal.symm (D.host.art u), ?_, ?_⟩
  · intro h1
    apply hu1
    have := congrArg D.host.gal h1
    rwa [MulEquiv.apply_symm_apply, map_one] at this
  · exact (D.host.der.inertia p P _).2 ⟨u, hu', by rw [MulEquiv.apply_symm_apply]⟩
private theorem exists_unit_q (D : D7) : ∃ u : (ZMod D.host.condN)ˣ,
    (u : ZMod D.host.condN).val ≡ 1 [MOD D.host.condN / D.host.q] ∧ D.host.art u ≠ 1 := by
  have hq := D.host.q_prime
  have hq4 := D.host.q_mod_four
  have hco := D.host.coprime_QSd_q
  obtain ⟨x, hx1, hx2⟩ := Nat.chineseRemainder hco 1 (D.host.q - 1)
  have hN : D.host.condN = (D.host.QS * D.host.d) * D.host.q := by
    simp only [Formalism.HC.HostRaw.condN]; ring
  have hq1 : Nat.Coprime (D.host.q - 1) D.host.q := by
    exact (Nat.coprime_self_sub_left hq.one_le).2 (Nat.coprime_one_left _)
  have hcop : Nat.Coprime x D.host.condN := by
    rw [hN]
    refine Nat.Coprime.mul_right ?_ ?_
    · rw [Nat.Coprime, hx1.gcd_eq, Nat.gcd_one_left]
    · rw [Nat.Coprime, hx2.gcd_eq]; exact hq1
  have hval := D.host.val_unitOfCoprime hcop
  refine ⟨ZMod.unitOfCoprime x hcop, ?_, fun h1 => ?_⟩
  · have hd : D.host.condN / D.host.q = D.host.QS * D.host.d := by
      rw [hN, Nat.mul_div_cancel _ hq.pos]
    rw [hd]
    exact (hval.of_dvd (hN ▸ dvd_mul_right _ _)).trans hx1
  · have h := D.host.flPS (ZMod.unitOfCoprime x hcop)
    rw [h1, Formalism.HC.jacobi_congr ((hval.of_dvd D.host.q_dvd_condN).trans hx2)] at h
    have h3 : jacobiSym ((D.host.q - 1 : ℕ) : ℤ) D.host.q = jacobiSym (-1) D.host.q := by
      refine jacobiSym.mod_left' ?_
      rw [Nat.cast_sub hq.one_le, Nat.cast_one, sub_eq_neg_add, Int.add_emod_right]
    rw [h3, jacobiSym.at_neg_one (Nat.odd_iff.2 (by omega)), ZMod.χ₄_nat_three_mod_four hq4] at h
    exact absurd (show (1 : ℤ) = -1 from h) (by decide)
end SlopeTestRemainingChoices
end Formalism.MainNotions.UnusedSlot33
end
end

set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot33
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory Formalism.TwoAdicCyclotomicDecomposition Ideal
open scoped Pointwise
open Formalism.MainNotions.UnusedSlot33.SlopeTestRemainingChoices
open Formalism.MainNotions.UnusedSlot33.SlopeTestRemainingChoices
namespace Formalism.MainNotions.UnusedSlot33.SlopeTestRemainingChoices
theorem _root_.solution (D : D7) (p : ℕ) (hp : p.Prime) :
    1 < (span {(p : ℤ)}).ramificationIdxIn (𝓞 D.host.E) ↔ p ∣ D.host.condN := by
  have hEgal := D.host.galois
  have : IsGaloisGroup Gal(D.host.E/ℚ) ℤ (𝓞 D.host.E) :=
    IsGaloisGroup.of_isFractionRing _ _ _ ℚ D.host.E
  have := span_prime hp
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨⟨P, hPp, hPl⟩⟩ : Nonempty ((span {(p : ℤ)}).primesOver (𝓞 D.host.E)) := inferInstance
  have hram : (∃ σ : D.host.E ≃ₐ[ℚ] D.host.E, σ ≠ 1 ∧ ∀ x : 𝓞 D.host.E, σ • x - x ∈ P) ↔
      p ∣ D.host.condN := by
    constructor
    · rintro ⟨σ, hσ1, hσ⟩
      by_contra hN
      exact hσ1 (((D.host.der.frob p hN P).2.2.2 σ).1 hσ)
    · intro hN
      rcases (D.host.dvd_condN_iff hp).1 hN with h | h | h
      · obtain ⟨u, hu, hu1⟩ := D.host.QS_exact p hp h
        exact ram_of_unit D p hp hN P u hu hu1
      · obtain ⟨u, hu, hu1⟩ := exists_unit_q D
        exact ram_of_unit D p hp hN P u (h ▸ hu) hu1
      · subst h
        refine ⟨D.host.gal.symm D.R.iod, fun h2 => ?_,
          (D.host.der.inertia_d P _).2 (Or.inr (D.host.gal.apply_symm_apply _))⟩
        have h3 : D.R.iod = 1 := by simpa using congrArg D.host.gal h2
        exact absurd (congrArg (fun g => g.1.2) h3) (by simp [Formalism.HC.Frame.iod])
  rw [← card_inertia_eq_ramificationIdxIn (G := Gal(D.host.E/ℚ)) (span {(p : ℤ)}) P, ← hram,
    Finite.one_lt_card_iff_nontrivial]
  constructor
  · intro hnt
    obtain ⟨⟨σ, hσ⟩, hne⟩ := exists_ne (1 : P.inertia Gal(D.host.E/ℚ))
    exact ⟨σ, fun h1 => hne (Subtype.ext h1), AddSubgroup.mem_inertia.1 hσ⟩
  · rintro ⟨σ, hσ1, hσ⟩
    exact ⟨⟨⟨σ, AddSubgroup.mem_inertia.2 hσ⟩, 1, fun h1 => hσ1 (congrArg Subtype.val h1)⟩⟩
end Formalism.MainNotions.UnusedSlot33.SlopeTestRemainingChoices
