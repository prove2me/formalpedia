-- Prove2me | solution 1 for GlobalTheory.FlagMeas.CompactAlg.exists_flag_algebra
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T01:22:51.086319+00:00
-- url     : https://prove2.me/submissions/88ca12a5-adba-462f-8da2-93c031f856e3

import Mathlib
import Definitions.hex_ac.hex_e1.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_SameKindIsometric
import Definitions.hex_dd.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsAlgebrasMaxCompactAndLeviInter
import Theorems.hex_56.hex_66.Thm_GlobalTheory_FlagMeas_CompactAlg_exists_proj
import Theorems.hex_7e.hex_c3.Thm_GlobalTheory_FlagMeas_CompactAlg_finrank_commutant
import Theorems.hex_d4.hex_29.Thm_GlobalTheory_FlagMeas_CompactAlg_exists_trace_eq_nat
import Theorems.hex_eb.hex_eb.Thm_GlobalTheory_FlagMeas_CompactAlg_trace_Jm
import Theorems.hex_f5.hex_cf.Thm_GlobalTheory_FlagMeas_CompactAlg_commute_proj_iff
import Theorems.hex_e5.hex_94.Thm_GlobalTheory_FlagMeas_CompactAlg_half_idem
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_aa.hex_83.Thm_Formalism_REAL_Jm_mul_self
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



set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
noncomputable section
open GlobalTheory GlobalTheory.FlagMeas GlobalTheory.FlagMeas.CompactAlg
variable {n : ℕ}
namespace GlobalTheory.FlagMeas.CompactAlg
theorem _root_.solution (ε : Fin n → Bool) {a : ℕ} (j : Fin a → ℕ)
    (W : Fin (a + 1) → Submodule ℂ (Fin n → ℂ)) (hW : IsIsoFlag ε j W) (p q : ℕ)
    (hp : (univ.filter fun a => ε a = true).card = p) (hq : (univ.filter fun a => ε a = false).card = q) :
    ∃ B : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ),
      (∀ X, X ∈ B ↔ Formalism.REAL.Jm ε * X = X * Formalism.REAL.Jm ε ∧ ∀ i, ∀ y ∈ W i, X *ᵥ y ∈ W i ∧ Xᴴ *ᵥ y ∈ W i) ∧
      Module.finrank ℂ B = (p - ∑ i, j i) ^ 2 + (q - ∑ i, j i) ^ 2 + ∑ i, j i ^ 2 := by
  obtain ⟨hW0, hmono, hrk, hiso⟩ := hW
  obtain ⟨htJ, hn⟩ := trace_Jm ε p q hp hq
  have hJ := Formalism.REAL.Jm_mul_self ε
  set J := Formalism.REAL.Jm ε with hJdef
  have hJJ : ∀ X : Matrix (Fin n) (Fin n) ℂ, J * (J * X) = X := fun X => by rw [← mul_assoc, hJ, one_mul]
  choose P hP0 hP1 hP2 hPt using fun i => exists_proj (W i)
  have hPP : ∀ i k, i ≤ k → P k * P i = P i := fun i k h => Matrix.ext_iff_mulVec.2 fun y => by
    rw [← mulVec_mulVec]; exact hP2 k _ (hmono h (hP1 i y))
  have hPP' : ∀ i k, i ≤ k → P i * P k = P i := fun i k h => by
    have := congrArg conjTranspose (hPP i k h)
    rwa [conjTranspose_mul, hP0, hP0] at this
  have hPJ : ∀ i k, P i * (J * P k) = 0 := fun i k => by
    ext r s
    have := hiso _ (hmono (Fin.le_last i) (hP1 i (Pi.single r 1))) _
      (hmono (Fin.le_last k) (hP1 k (Pi.single s 1)))
    rw [star_mulVec, hP0, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, mul_assoc] at this
    simpa [← Pi.single_star] using this
  have hPz : P 0 = 0 := Matrix.ext_iff_mulVec.2 fun y => by
    have := hP1 0 y
    rw [hW0] at this
    simpa using this
  let Q : Fin a → Matrix (Fin n) (Fin n) ℂ := fun i => P i.succ - P i.castSucc
  have hQJ : ∀ i k, Q i * (J * Q k) = 0 := fun i k => by
    simp only [Q, mul_sub, sub_mul, hPJ, sub_zero]
  have hQQ : ∀ i, Q i * Q i = Q i := fun i => by
    have h : i.castSucc ≤ i.succ := (Fin.castSucc_lt_succ).le
    simp only [Q, mul_sub, sub_mul, hPP _ _ le_rfl, hPP _ _ h, hPP' _ _ h, sub_self, sub_zero]
  have hQQ' : ∀ i k, i ≠ k → Q i * Q k = 0 := fun i k hik => by
    rcases lt_or_gt_of_ne hik with h | h
    · have h1 : i.succ ≤ k.castSucc := Fin.succ_le_castSucc_iff.2 h
      have h2 : i.succ ≤ k.succ := Fin.succ_le_succ_iff.2 h.le
      have h3 : i.castSucc ≤ k.castSucc := Fin.castSucc_le_castSucc_iff.2 h.le
      have h4 : i.castSucc ≤ k.succ := h3.trans (Fin.castSucc_lt_succ).le
      simp only [Q, mul_sub, sub_mul, hPP' _ _ h1, hPP' _ _ h2, hPP' _ _ h3, hPP' _ _ h4, sub_self]
    · have h1 : k.succ ≤ i.castSucc := Fin.succ_le_castSucc_iff.2 h
      have h2 : k.succ ≤ i.succ := Fin.succ_le_succ_iff.2 h.le
      have h3 : k.castSucc ≤ i.castSucc := Fin.castSucc_le_castSucc_iff.2 h.le
      have h4 : k.castSucc ≤ i.succ := h3.trans (Fin.castSucc_lt_succ).le
      simp only [Q, mul_sub, sub_mul, hPP _ _ h1, hPP _ _ h2, hPP _ _ h3, hPP _ _ h4, sub_self]
  have hQt : ∀ i, (Q i).trace = j i := fun i => by
    simp only [Q, Matrix.trace_sub, hPt, hrk]; push_cast; ring
  have hQJt : ∀ i, (J * Q i).trace = 0 := fun i => by
    rw [← hQQ, ← mul_assoc, Matrix.trace_mul_comm, hQJ, Matrix.trace_zero]
  let e₀ : Fin a ⊕ Fin a → Matrix (Fin n) (Fin n) ℂ := Sum.elim Q fun i => J * (Q i * J)
  have he₀ : OrthogonalIdempotents e₀ := by
    constructor
    · rintro (i | i)
      · exact hQQ i
      · change J * (Q i * J) * (J * (Q i * J)) = J * (Q i * J)
        simp only [mul_assoc, hJJ]
        rw [← mul_assoc (Q i), hQQ]
    · rintro (i | i) (k | k) hik
      · exact hQQ' i k (fun h => hik (by rw [h]))
      · change Q i * (J * (Q k * J)) = 0
        rw [← mul_assoc J, ← mul_assoc, hQJ, zero_mul]
      · change J * (Q i * J) * Q k = 0
        simp only [mul_assoc, hQJ, mul_zero]
      · change J * (Q i * J) * (J * (Q k * J)) = 0
        simp only [mul_assoc, hJJ]
        rw [← mul_assoc (Q i), hQQ' i k (fun h => hik (by rw [h])), zero_mul, mul_zero]
  have he := CompleteOrthogonalIdempotents.option he₀
  set R : Matrix (Fin n) (Fin n) ℂ := 1 - ∑ i, e₀ i with hR
  have hR' : R = 1 - (∑ i, Q i + ∑ i, J * (Q i * J)) := by rw [hR, Fintype.sum_sum_type]; rfl
  have hJR : J * R = R * J := by
    simp only [hR', mul_sub, sub_mul, mul_add, add_mul, Finset.mul_sum, Finset.sum_mul, mul_assoc, hJJ, hJ,
      mul_one, one_mul]
    rw [add_comm]
  have hRR : R * R = R := he.idem none
  have ht2 : ∀ i, (J * (Q i * J)).trace = j i := fun i => by
    rw [Matrix.trace_mul_comm, mul_assoc, hJ, mul_one, hQt]
  have ht3 : ∀ i, (J * (J * (Q i * J))).trace = 0 := fun i => by
    rw [hJJ, Matrix.trace_mul_comm, hQJt]
  have hRt : R.trace = p + q - 2 * ((∑ i, j i : ℕ) : ℂ) := by
    simp only [hR', Matrix.trace_sub, Matrix.trace_add, Matrix.trace_sum, hQt, ht2, Matrix.trace_one,
      Fintype.card_fin, hn]
    push_cast; ring
  have hJRt : (J * R).trace = p - q := by
    simp only [hR', mul_sub, mul_add, Finset.mul_sum, Matrix.trace_sub, Matrix.trace_add, Matrix.trace_sum,
      hQJt, ht3, mul_one, htJ]
    simp
  have hle : ∀ s : ℂ, s * s = 1 → ∃ m : ℕ, (1 / 2 : ℂ) * (R.trace + s * (J * R).trace) = m := by
    intro s hs
    obtain ⟨m, hm⟩ := exists_trace_eq_nat _ (half_idem J R hJ hJR hRR s hs)
    exact ⟨m, by simpa [mul_add] using hm⟩
  have hjp : ∑ i, j i ≤ p := by
    obtain ⟨m, hm⟩ := hle 1 (by ring)
    rw [hRt, hJRt] at hm
    have : (p : ℂ) = ((∑ i, j i + m : ℕ) : ℂ) := by rw [Nat.cast_add]; linear_combination hm
    have := Nat.cast_injective this
    omega
  have hjq : ∑ i, j i ≤ q := by
    obtain ⟨m, hm⟩ := hle (-1) (by ring)
    rw [hRt, hJRt] at hm
    have : (q : ℂ) = ((∑ i, j i + m : ℕ) : ℂ) := by rw [Nat.cast_add]; linear_combination hm
    have := Nat.cast_injective this
    omega
  refine ⟨commutant J (fun o : Option (Fin a ⊕ Fin a) => o.elim R e₀), fun X => ?_, ?_⟩
  · refine and_congr_right fun hX => ?_
    simp_rw [← fun i => commute_proj_iff (W i) (P i) (hP0 i) (hP1 i) (hP2 i) X]
    constructor
    · intro h i
      induction i using Fin.induction with
      | zero => simp [hPz]
      | succ i ih =>
        have : Q i * X = X * Q i := h (some (Sum.inl i))
        simp only [Q, sub_mul, mul_sub, ih] at this
        exact sub_left_injective this
    · intro h
      have c1 : ∀ i, Q i * X = X * Q i := fun i => by simp only [Q, sub_mul, mul_sub, h]
      have c2 : ∀ i, J * (Q i * J) * X = X * (J * (Q i * J)) := fun i => by
        rw [mul_assoc, mul_assoc, hX, ← mul_assoc (Q i), c1, mul_assoc X, ← mul_assoc J, hX, mul_assoc]
      rintro (_ | i | i)
      · change R * X = X * R
        simp only [hR', sub_mul, mul_sub, add_mul, mul_add, Finset.sum_mul, Finset.mul_sum, c1, c2, one_mul,
          mul_one]
      · exact c1 i
      · exact c2 i
  · have h := finrank_commutant J hJ _ he (by
      rintro (_ | i | i)
      · exact ⟨none, by change J * R * J = R; rw [hJR, mul_assoc, hJ, mul_one]⟩
      · exact ⟨some (Sum.inr i), mul_assoc _ _ _⟩
      · exact ⟨some (Sum.inl i), by
          change J * (J * (Q i * J)) * J = Q i; rw [hJJ, mul_assoc, hJ, mul_one]⟩)
    rw [Fintype.sum_option, Fintype.sum_sum_type] at h
    simp only [Option.elim, e₀, Sum.elim_inl, Sum.elim_inr, hQt, hQJt, ht2, ht3, hRt, hJRt] at h
    apply Nat.cast_injective (R := ℂ)
    refine h.trans ?_
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_pow, Nat.cast_pow, Nat.cast_sub hjp, Nat.cast_sub hjq,
      Nat.cast_sum (f := fun i => j i ^ 2)]
    simp only [Nat.cast_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
    ring
end GlobalTheory.FlagMeas.CompactAlg
