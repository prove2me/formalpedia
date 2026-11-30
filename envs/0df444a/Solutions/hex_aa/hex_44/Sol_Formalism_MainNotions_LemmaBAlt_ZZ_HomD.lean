-- Prove2me | solution 1 for Formalism.MainNotions.LemmaBAlt.ZZ_HomD
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T21:21:17.829542+00:00
-- url     : https://prove2.me/submissions/22653f17-45db-4a9d-98a0-644b140b742c

import Definitions.hex_0e.hex_b5.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_ColumnKernelComponentsIntegral
import Definitions.hex_15.hex_1a.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_LiftedColumnMultidegree
import Theorems.hex_5d.hex_1b.Thm_Formalism_MainNotions_LemmaBAlt_HomD_zero
import Theorems.hex_0b.hex_b9.Thm_Formalism_MainNotions_LemmaBAlt_HomD_one
import Theorems.hex_f1.hex_9f.Thm_Formalism_MainNotions_LemmaBAlt_HomD_pow
import Theorems.hex_3e.hex_c6.Thm_Formalism_MainNotions_LemmaBAlt_colStep_HomD
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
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
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
namespace Formalism.MainNotions.LemmaBAlt
section Deg
variable {R : Type*} [CommRing R] {N k : ℕ}
private theorem pow_toNat_mul_pow_toNat_eq_of_le (p : ℕ) {u v w : ℤ} (h1 : u ≤ v) (h2 : v ≤ w) :
    p ^ (w - v).toNat * p ^ (v - u).toNat = p ^ (w - u).toNat := by
  rw [← pow_add]
  congr 1
  omega
private theorem dgS_eq_zero_of_none_used (p : ℕ) (pos : Fin N → ℤ) (mu : Fin (N + 1) → Fin k → ℤ) (c : ℤ) (j : ℕ) (s : ℤ)
    (h : ∀ i : Fin N, i.val < j → ¬ IsUsed mu c i) : dgS p pos mu c j s = 0 := by
  funext i
  simp only [dgS, Pi.zero_apply]
  rw [if_neg]
  rintro ⟨h1, h2⟩
  exact h i h1 h2
private theorem dgS_succ_eq_of_not_used (p : ℕ) (pos : Fin N → ℤ) (mu : Fin (N + 1) → Fin k → ℤ) (c : ℤ) (j : ℕ) (hj : j < N)
    (hu : ¬ IsUsed mu c ⟨j, hj⟩) (s : ℤ) : dgS p pos mu c (j + 1) s = dgS p pos mu c j s := by
  funext i
  simp only [dgS]
  split_ifs with h1 h2 h2
  · rfl
  · exfalso
    apply h2
    refine ⟨?_, h1.2⟩
    by_cases h : i.val < j
    · exact h
    · have e : i = ⟨j, hj⟩ := Fin.ext (show i.val = j by have := h1.1; omega)
      subst e
      exact absurd h1.2 hu
  · exfalso
    exact h1 ⟨Nat.lt_succ_of_lt h2.1, h2.2⟩
  · rfl
private theorem eI_eq_dgS_succ_of_first_used (p : ℕ) (pos : Fin N → ℤ) (mu : Fin (N + 1) → Fin k → ℤ) (c : ℤ) (j : ℕ) (hj : j < N)
    (hu : IsUsed mu c ⟨j, hj⟩) (h : ∀ i : Fin N, i.val < j → ¬ IsUsed mu c i) :
    eI ⟨j, hj⟩ + 1 • (0 : Fin N → ℕ) = dgS p pos mu c (j + 1) (pos ⟨j, hj⟩) := by
  funext i
  simp only [Pi.add_apply, smul_zero, Pi.zero_apply, add_zero, eI, dgS]
  by_cases hij : i.val = j
  · have e : i = ⟨j, hj⟩ := Fin.ext hij
    subst e
    simp [hu]
  · have hne : i ≠ ⟨j, hj⟩ := fun e => hij (by rw [e])
    rw [if_neg hne, if_neg]
    rintro ⟨h1, h2⟩
    exact h i (by omega) h2
private theorem eI_add_pow_smul_dgS_eq_dgS_succ_of_used (p : ℕ) (pos : Fin N → ℤ) (mu : Fin (N + 1) → Fin k → ℤ) (c : ℤ) (j : ℕ) (hj : j < N)
    (sl : ℤ) (hu : IsUsed mu c ⟨j, hj⟩) (hsl : sl ≤ pos ⟨j, hj⟩)
    (hle : ∀ i : Fin N, i.val < j → IsUsed mu c i → pos i ≤ sl) :
    eI ⟨j, hj⟩ + p ^ (pos ⟨j, hj⟩ - sl).toNat • dgS p pos mu c j sl = dgS p pos mu c (j + 1) (pos ⟨j, hj⟩) := by
  funext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, eI, dgS]
  by_cases hij : i.val = j
  · have e : i = ⟨j, hj⟩ := Fin.ext hij
    subst e
    simp [hu]
  · have hne : i ≠ ⟨j, hj⟩ := fun e => hij (by rw [e])
    rw [if_neg hne, zero_add]
    by_cases hU : IsUsed mu c i
    · by_cases hlt : i.val < j
      · rw [if_pos ⟨hlt, hU⟩, if_pos ⟨by omega, hU⟩]
        exact pow_toNat_mul_pow_toNat_eq_of_le p (hle i hlt hU) hsl
      · rw [if_neg (fun h => hlt h.1), if_neg (fun h => by have := h.1; omega)]
        simp
    · rw [if_neg (fun h => hU h.2), if_neg (fun h => hU h.2)]
      simp
private theorem pow_smul_dgS_eq_dgS_of_le (p : ℕ) (pos : Fin N → ℤ) (mu : Fin (N + 1) → Fin k → ℤ) (c : ℤ) (j : ℕ) (s sl : ℤ)
    (hsl : sl ≤ s) (hle : ∀ i : Fin N, i.val < j → IsUsed mu c i → pos i ≤ sl) :
    p ^ (s - sl).toNat • dgS p pos mu c j sl = dgS p pos mu c j s := by
  funext i
  simp only [Pi.smul_apply, smul_eq_mul, dgS]
  split_ifs with h
  · exact pow_toNat_mul_pow_toNat_eq_of_le p (hle i h.1 h.2) hsl
  · simp
private theorem homD_KKs_and_slot_properties (p : ℕ) (x : Fin N → Fin k → MvPolynomial (Fin N × Fin k) R) (pos : Fin N → ℤ)
    (mu : Fin (N + 1) → Fin k → ℤ) (c : ℤ) (hmono : Monotone pos) (hx : ∀ i b, HomD (eI i) (x i b)) (j : ℕ) :
    j ≤ N →
      ((KKs p x pos mu c j).2 = none →
        (∀ i : Fin N, i.val < j → ¬ IsUsed mu c i) ∧ ∀ J, HomD 0 ((KKs p x pos mu c j).1 J)) ∧
      (∀ sl, (KKs p x pos mu c j).2 = some sl →
        (∃ i₀ : Fin N, i₀.val < j ∧ IsUsed mu c i₀ ∧ pos i₀ = sl) ∧
        (∀ i : Fin N, i.val < j → IsUsed mu c i → pos i ≤ sl) ∧
        ∀ J, HomD (dgS p pos mu c j sl) ((KKs p x pos mu c j).1 J)) := by
  induction j with
  | zero =>
    intro _
    refine ⟨fun _ => ⟨fun i hi => absurd hi (Nat.not_lt_zero _), fun J => ?_⟩, fun sl hsl => ?_⟩
    · simp only [KKs, extOne]
      split_ifs
      · exact HomD.one
      · exact HomD.zero _
    · simp [KKs] at hsl
  | succ j ih =>
    intro hj
    have hjN : j < N := hj
    obtain ⟨ihN, ihS⟩ := ih (Nat.le_of_lt hjN)
    have hmax : ∀ i : Fin N, i.val < j + 1 → pos i ≤ pos ⟨j, hjN⟩ :=
      fun i hi => hmono (Fin.le_iff_val_le_val.2 (Nat.lt_succ_iff.1 hi))
    by_cases heq : colH (mu ⟨j, by omega⟩) c = colH (mu ⟨j + 1, by omega⟩) c
    · have hu : ¬ IsUsed mu c ⟨j, hjN⟩ := fun h => h heq
      have hK : KKs p x pos mu c (j + 1) = KKs p x pos mu c j := by
        simp only [KKs, dif_pos hjN, if_pos heq]
      rw [hK]
      refine ⟨fun hn => ?_, fun sl hs => ?_⟩
      · obtain ⟨h1, h2⟩ := ihN hn
        refine ⟨fun i hi hU => ?_, h2⟩
        by_cases hij : i.val = j
        · have e : i = ⟨j, hjN⟩ := Fin.ext hij
          subst e
          exact hu hU
        · exact h1 i (by omega) hU
      · obtain ⟨⟨i₀, hi₀, hU₀, he₀⟩, h2, h3⟩ := ihS sl hs
        refine ⟨⟨i₀, by omega, hU₀, he₀⟩, fun i hi hU => ?_, ?_⟩
        · by_cases hij : i.val = j
          · have e : i = ⟨j, hjN⟩ := Fin.ext hij
            subst e
            exact absurd hU hu
          · exact h2 i (by omega) hU
        · intro J
          rw [dgS_succ_eq_of_not_used p pos mu c j hjN hu sl]
          exact h3 J
    · have hu : IsUsed mu c ⟨j, hjN⟩ := heq
      cases hst : (KKs p x pos mu c j).2 with
      | none =>
        obtain ⟨h1, h2⟩ := ihN hst
        have hK : KKs p x pos mu c (j + 1) =
            (colStep c (colH (mu ⟨j, by omega⟩) c) (colH (mu ⟨j + 1, by omega⟩) c) (x ⟨j, hjN⟩)
              (powC 1 (KKs p x pos mu c j).1), some (pos ⟨j, hjN⟩)) := by
          simp only [KKs, dif_pos hjN, if_neg heq, hst]
        rw [hK]
        refine ⟨fun hn => by simp at hn, fun sl hs => ?_⟩
        simp at hs
        subst hs
        refine ⟨⟨⟨j, hjN⟩, by simp, hu, rfl⟩, fun i hi _ => hmax i hi, fun J => ?_⟩
        rw [← eI_eq_dgS_succ_of_first_used p pos mu c j hjN hu h1]
        exact colStep_HomD c _ _ heq ⟨j, hjN⟩ _ _ _ (hx ⟨j, hjN⟩) (fun J => (h2 J).pow 1) J
      | some sl0 =>
        obtain ⟨⟨i₀, hi₀, hU₀, he₀⟩, h2, h3⟩ := ihS sl0 hst
        have hK : KKs p x pos mu c (j + 1) =
            (colStep c (colH (mu ⟨j, by omega⟩) c) (colH (mu ⟨j + 1, by omega⟩) c) (x ⟨j, hjN⟩)
              (powC (p ^ (pos ⟨j, hjN⟩ - sl0).toNat) (KKs p x pos mu c j).1), some (pos ⟨j, hjN⟩)) := by
          simp only [KKs, dif_pos hjN, if_neg heq, hst]
        rw [hK]
        refine ⟨fun hn => by simp at hn, fun sl hs => ?_⟩
        simp at hs
        subst hs
        have hsl : sl0 ≤ pos ⟨j, hjN⟩ := by rw [← he₀]; exact hmax i₀ (by omega)
        refine ⟨⟨⟨j, hjN⟩, by simp, hu, rfl⟩, fun i hi _ => hmax i hi, fun J => ?_⟩
        rw [← eI_add_pow_smul_dgS_eq_dgS_succ_of_used p pos mu c j hjN sl0 hu hsl h2]
        exact colStep_HomD c _ _ heq ⟨j, hjN⟩ _ _ _ (hx ⟨j, hjN⟩) (fun J => (h3 J).pow _) J
end Deg
section Clause2
variable (p f : ℕ) [Fact p.Prime] {O : Type} [CommRing O] [IsDomain O] [Algebra (WF p f) O] {N k : ℕ}
end Clause2
end Formalism.MainNotions.LemmaBAlt
end
end

set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
open Formalism Formalism.MainNotions Formalism.MainNotions.LemmaBAlt
variable {R : Type*} [CommRing R] {N k : ℕ}
namespace Formalism.MainNotions.LemmaBAlt
theorem _root_.solution (p : ℕ) (x : Fin N → Fin k → MvPolynomial (Fin N × Fin k) R) (pos : Fin N → ℤ)
    (mu : Fin (N + 1) → Fin k → ℤ) (c : ℤ) (hmono : Monotone pos) (hx : ∀ i b, HomD (eI i) (x i b))
    (j : ℕ) (hj : j ≤ N) :
    ∀ s : ℤ, (∀ i : Fin N, i.val < j → IsUsed mu c i → pos i ≤ s) → ∀ J,
      HomD (dgS p pos mu c j s) (ZZ p x pos mu c j s J) := by
  intro s hs J
  obtain ⟨hN', hS⟩ := homD_KKs_and_slot_properties p x pos mu c hmono hx j hj
  cases hst : (KKs p x pos mu c j).2 with
  | none =>
    obtain ⟨h1, h2⟩ := hN' hst
    have hZ : ZZ p x pos mu c j s J = (KKs p x pos mu c j).1 J := by simp only [ZZ, hst]
    rw [hZ, dgS_eq_zero_of_none_used p pos mu c j s h1]
    exact h2 J
  | some sl =>
    obtain ⟨⟨i₀, hi₀, hU₀, he₀⟩, h2, h3⟩ := hS sl hst
    have hZ : ZZ p x pos mu c j s J = powC (p ^ (s - sl).toNat) (KKs p x pos mu c j).1 J := by
      simp only [ZZ, hst]
    have hsl : sl ≤ s := by rw [← he₀]; exact hs i₀ hi₀ hU₀
    rw [hZ, ← pow_smul_dgS_eq_dgS_of_le p pos mu c j s sl hsl h2]
    exact (h3 J).pow _
end Formalism.MainNotions.LemmaBAlt
