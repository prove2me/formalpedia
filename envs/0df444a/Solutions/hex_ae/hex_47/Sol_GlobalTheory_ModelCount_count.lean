-- Prove2me | solution 1 for GlobalTheory.ModelCount.count
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T18:20:46.157286+00:00
-- url     : https://prove2.me/submissions/c39167b3-918e-4170-b319-61a317e280b4

import Mathlib
import Definitions.hex_d6.hex_78.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistedModelAdmissibleCocycles
import Definitions.hex_d9.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_OnePlusPowerAssembly
import Definitions.hex_1a.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SenWeightSubquotientModelMemResiduesStatement
import Definitions.hex_05.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ModelObjAndAbcStatement
import Definitions.hex_dd.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PhiGammaLatticeFamiliesShiftInclusionStatement
import Definitions.hex_ab.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmissibleLetterDataWindowArithmeticStatement
import Definitions.hex_63.hex_de.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SenMultiplicityLatticeCountRelationStatement
import Definitions.hex_bf.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TwistedPhiGammaModelSenWeightCount
import Theorems.hex_22.hex_59.Thm_GlobalTheory_ModelCount_telescope
import Theorems.hex_f2.hex_6e.Thm_GlobalTheory_ModelCount_eq_of_cast_eq
import Theorems.hex_5a.hex_34.Thm_GlobalTheory_ModelCount_sum_resCount
import Theorems.hex_af.hex_58.Thm_GlobalTheory_ModelCount_exists_of_resCount_ne
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_d7.hex_ff.Thm_GlobalTheory_PhiGam_sh_le_sh
import Theorems.hex_8c.hex_ab.Thm_GlobalTheory_PhiGam_sh_sh_eq
import Theorems.hex_2e.hex_37.Thm_GlobalTheory_PhiGam_sh_zero_eq
import Theorems.hex_e6.hex_ad.Thm_GlobalTheory_T_admissibleLetterData_window_arithmetic
import Theorems.hex_0c.hex_be.Thm_GlobalTheory_T_obj_and_abc_of_model
import Theorems.hex_6a.hex_9a.Thm_GlobalTheory_T_phiGamma_lattice_families_shift_inclusion
import Theorems.hex_43.hex_98.Thm_GlobalTheory_T_senMultiplicity_lattice_count_relation
import Theorems.hex_df.hex_2d.Thm_GlobalTheory_T_senWeight_subquotient_model_mem_residues
import Theorems.hex_7a.hex_16.Thm_GlobalTheory_WindowArith_eq_of_cast_eq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv



set_option autoImplicit false
open GlobalTheory.PhiGam GlobalTheory.AdmLoc GlobalTheory.Models
open scoped LaurentSeries PowerSeries
open GlobalTheory GlobalTheory.ModelCount
namespace GlobalTheory.ModelCount
theorem _root_.solution : ∀ {k G : Type} [Field k] [Group G] {l n : ℕ} [Fact l.Prime] [CharP k l] [NeZero n] {R : RingPG k l} (F : DFun R n G) {r : ℕ} {Dt : TopData n r} (M : ModTh F Dt), Dt.T1 l → Dt.T2 l → Dt.T3 l → ∀ N : Lats k n M.T.m, M.Model M.T N → (∀ i, M.Nstd i ≤ N i) → ∀ i, (∀ a : ℕ, a ≤ Dt.sg l i + 1 → sen ((F.D M.T).γ i) (N i) (a : k) = 0) ∧ (Dt.ty i = LType.G → ∑ j ∈ Finset.range (Dt.w i).toNat, sen ((F.D M.T).γ i) (N i) ((-Dt.w i + j : ℤ) : k) = Dt.d i) ∧ (Dt.ty i = LType.Bd → Dt.d i + ∑ a ∈ Finset.range ((Dt.wst i).toNat + 1), sen ((F.D M.T).γ i) (N i) (a : k) = r) := by
  intro k G _ _ l n _ _ _ R F r Dt M h1 h2 h3 N hN hle i
  have hNabc := (GlobalTheory.T.obj_and_abc_of_model F M M.T N hN).2
  have hSabc := (GlobalTheory.T.obj_and_abc_of_model F M M.T M.Nstd M.std_model).2
  have hs : Dt.sg l i = GlobalTheory.PhiGam.sg l Dt.h i := rfl
  have hsh := GlobalTheory.T.phiGamma_lattice_families_shift_inclusion (F.D M.T) Dt.h Dt.w N M.Nstd hNabc.1 hSabc.1 hNabc.2.1 hSabc.2.1 i
  rw [← hs] at hsh
  have hP : N i ≤ sh (-(Dt.sg l i : ℤ)) (M.Nstd i) := by
    have h' := sh_le_sh (-(Dt.sg l i : ℤ)) hsh
    rwa [sh_sh_eq, neg_add_cancel, sh_zero_eq] at h'
  have tel := fun y : ℤ => GlobalTheory.T.senMultiplicity_lattice_count_relation R ((F.D M.T).γ i) ((F.D M.T).γ_semi i) (N i) (M.Nstd i)
    (hNabc.1 i) (hSabc.1 i) (hle i) (hNabc.2.2 i) (hSabc.2.2 i) (Dt.sg l i) hP (y : k)
  have rel : ∀ y : ℤ, sen ((F.D M.T).γ i) (N i) (y : k) + qmult ((F.D M.T).γ i) (N i) (M.Nstd i) ((y + 1 : ℤ) : k) =
      sen ((F.D M.T).γ i) (M.Nstd i) (y : k) + qmult ((F.D M.T).γ i) (N i) (M.Nstd i) (y : k) := by
    intro y
    rw [Int.cast_add, Int.cast_one]
    exact (tel y).1
  have mz : ∀ y : ℤ, qmult ((F.D M.T).γ i) (N i) (M.Nstd i) (y : k) ≠ 0 →
      ∃ j : ℕ, 1 ≤ j ∧ j ≤ Dt.sg l i ∧ ∃ u ∈ Dt.U i, (u : k) = ((y - j + Dt.w i : ℤ) : k) := by
    intro y hy
    obtain ⟨j, hj1, hj2, hj⟩ := (tel y).2 hy
    rw [M.std_sen] at hj
    obtain ⟨u, hu, hux⟩ := exists_of_resCount_ne hj
    refine ⟨j, hj1, hj2, u, hu, ?_⟩
    push_cast at hux ⊢
    linear_combination hux
  have sz : ∀ y : ℤ, sen ((F.D M.T).γ i) (N i) (y : k) ≠ 0 → ∃ u ∈ Dt.U i, (u : k) = ((y + Dt.w i : ℤ) : k) := by
    intro y hy
    obtain ⟨u, hu, hux⟩ := GlobalTheory.T.senWeight_subquotient_model_mem_residues F M h1 h2 h3 M.T M.T LinearMap.id LinearMap.id N (fun _ _ => rfl)
      (fun _ _ hab => hab) (fun _ _ => rfl) (fun b => ⟨b, rfl⟩) hN i (y : k) hy
    refine ⟨u, hu, ?_⟩
    push_cast at hux ⊢
    linear_combination hux
  obtain ⟨-, hwin, hG, hB⟩ := GlobalTheory.T.admissibleLetterData_window_arithmetic (k := k) Dt h1 h2 h3 i
  have hT1 := h1 i
  have ht := Dt.one_le_letterBlockLength
  have e1 : qmult ((F.D M.T).γ i) (N i) (M.Nstd i) ((0 : ℤ) : k) = 0 := by
    by_contra hne
    obtain ⟨j, hj1, hj2, u, hu, hux⟩ := mz 0 hne
    exact hwin u hu _ (by omega) (by omega) hux
  refine ⟨?_, ?_, ?_⟩
  · intro a ha
    by_contra hne
    obtain ⟨u, hu, hux⟩ := sz a (by simpa using hne)
    exact hwin u hu _ (by omega) (by omega) hux
  · intro hG'
    obtain ⟨hGU, hGc, hw1, hwt⟩ := hG hG'
    have hL : ((Dt.w i).toNat : ℤ) = Dt.w i := Int.toNat_of_nonneg (by omega)
    have tl := telescope (fun y => sen ((F.D M.T).γ i) (N i) (y : k)) (fun y => sen ((F.D M.T).γ i) (M.Nstd i) (y : k))
      (fun y => qmult ((F.D M.T).γ i) (N i) (M.Nstd i) (y : k)) rel (-Dt.w i) (Dt.w i).toNat
    have e0 : qmult ((F.D M.T).γ i) (N i) (M.Nstd i) ((-Dt.w i + ((Dt.w i).toNat : ℤ) : ℤ) : k) = 0 := by
      rw [hL, neg_add_cancel]
      exact e1
    have e2 : qmult ((F.D M.T).γ i) (N i) (M.Nstd i) ((-Dt.w i : ℤ) : k) = 0 := by
      by_contra hne
      obtain ⟨j, hj1, hj2, u, hu, hux⟩ := mz (-Dt.w i) hne
      exact hGU u hu _ (by omega) (by omega) hux
    have hsum := sum_resCount (k := k) (Dt.U i) (Dt.w i) 0 (Dt.w i).toNat (· < Dt.w i) (by
      intro u hu
      have hr := Dt.range i u (Multiset.mem_add.mpr (Or.inl hu))
      refine ⟨fun _ => ⟨by omega, by omega⟩, fun y hy0 hyL hc => ?_⟩
      rcases Multiset.mem_add.mp hu with hlow | hcl
      · have hb := Dt.lowG i hG' u (Multiset.mem_add.mpr (Or.inl hlow))
        have hy := eq_of_cast_eq l hc (by omega) (by omega)
        exact ⟨hy, by omega⟩
      · exact absurd hc (hGc u hcl y hy0 (by omega)))
    have e3 : ∀ j : ℕ, ((0 : ℤ) + (j : ℤ) - Dt.w i) = -Dt.w i + j := fun j => by ring
    simp only [e3] at hsum
    have hsum' : ∑ j ∈ Finset.range (Dt.w i).toNat, sen ((F.D M.T).γ i) (M.Nstd i) ((-Dt.w i + j : ℤ) : k) = Dt.d i := by
      change _ = Multiset.card ((Dt.U i).filter (· < Dt.w i))
      rw [← hsum]
      exact Finset.sum_congr rfl (fun j _ => M.std_sen i _)
    rw [e0, e2, hsum'] at tl
    omega
  · intro hB'
    obtain ⟨hBU, hBc, htw, hwη⟩ := hB hB'
    have hwst : Dt.wst i = (Dt.h i : ℤ) - Dt.w i := rfl
    have hL : ((Dt.wst i).toNat : ℤ) = Dt.wst i := Int.toNat_of_nonneg (by omega)
    have tl := telescope (fun y => sen ((F.D M.T).γ i) (N i) (y : k)) (fun y => sen ((F.D M.T).γ i) (M.Nstd i) (y : k))
      (fun y => qmult ((F.D M.T).γ i) (N i) (M.Nstd i) (y : k)) rel 0 ((Dt.wst i).toNat + 1 + (Dt.sg l i + 1))
    have e0 : qmult ((F.D M.T).γ i) (N i) (M.Nstd i)
        (((0 : ℤ) + (((Dt.wst i).toNat + 1 + (Dt.sg l i + 1) : ℕ) : ℤ) : ℤ) : k) = 0 := by
      by_contra hne
      obtain ⟨j, hj1, hj2, u, hu, hux⟩ := mz _ hne
      exact hBU u hu _ (by push_cast; omega) (by push_cast; omega) hux
    rw [e0, e1, Finset.sum_range_add] at tl
    have hz : ∑ j ∈ Finset.range (Dt.sg l i + 1),
        sen ((F.D M.T).γ i) (N i) (((0 : ℤ) + (((Dt.wst i).toNat + 1 + j : ℕ) : ℤ) : ℤ) : k) = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      have hj' := Finset.mem_range.mp hj
      by_contra hne
      obtain ⟨u, hu, hux⟩ := sz _ hne
      exact hBU u hu _ (by push_cast; omega) (by push_cast; omega) hux
    rw [hz] at tl
    have hsum := sum_resCount (k := k) (Dt.U i) (Dt.w i) (Dt.w i) ((Dt.wst i).toNat + 1 + (Dt.sg l i + 1))
      (fun u => ¬ u < Dt.w i) (by
      intro u hu
      have hr := Dt.range i u (Multiset.mem_add.mpr (Or.inl hu))
      refine ⟨fun _ => ⟨by omega, by push_cast; omega⟩, fun y hy0 hyL hc => ?_⟩
      push_cast at hyL
      rcases Multiset.mem_add.mp hu with hlow | hcl
      · have hb := Dt.lowBd i hB' u (Multiset.mem_add.mpr (Or.inl hlow))
        have hy := eq_of_cast_eq l hc (by omega) (by omega)
        exact ⟨hy, by omega⟩
      · by_cases hyh : y ≤ (Dt.h i : ℤ)
        · exact absurd hc (hBc u hcl y (by omega) hyh)
        · exact absurd hc (hBU u (Multiset.mem_add.mpr (Or.inr hcl)) y (by omega) (by omega)))
    have e3 : ∀ j : ℕ, (Dt.w i + (j : ℤ) - Dt.w i) = 0 + j := fun j => by ring
    simp only [e3] at hsum
    have hsum' : ∑ j ∈ Finset.range ((Dt.wst i).toNat + 1 + (Dt.sg l i + 1)),
        sen ((F.D M.T).γ i) (M.Nstd i) (((0 : ℤ) + j : ℤ) : k) = Multiset.card ((Dt.U i).filter (fun u => ¬ u < Dt.w i)) := by
      rw [← hsum]
      exact Finset.sum_congr rfl (fun j _ => M.std_sen i _)
    rw [hsum'] at tl
    have hfirst : ∑ j ∈ Finset.range ((Dt.wst i).toNat + 1), sen ((F.D M.T).γ i) (N i) (((0 : ℤ) + j : ℤ) : k) =
        ∑ a ∈ Finset.range ((Dt.wst i).toNat + 1), sen ((F.D M.T).γ i) (N i) (a : k) := by
      refine Finset.sum_congr rfl (fun j _ => ?_)
      simp
    have hsplit := congrArg Multiset.card (Multiset.filter_add_not (· < Dt.w i) (Dt.U i))
    rw [Multiset.card_add] at hsplit
    have hU : Multiset.card (Dt.U i) = r := Dt.card_eq i
    have hd : Dt.d i = Multiset.card ((Dt.U i).filter (· < Dt.w i)) := rfl
    rw [hfirst] at tl
    omega
end GlobalTheory.ModelCount
