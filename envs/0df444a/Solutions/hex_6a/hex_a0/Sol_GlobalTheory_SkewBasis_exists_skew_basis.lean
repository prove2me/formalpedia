-- Prove2me | solution 1 for GlobalTheory.SkewBasis.exists_skew_basis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T04:54:05.340476+00:00
-- url     : https://prove2.me/submissions/1a9cd6f1-d0da-4459-9d3c-27534184c652

import Mathlib
import Definitions.hex_ec.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LowersMulZero
import Definitions.hex_3a.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsNilpotentAlgebraIsotropicFlagUnipotentRadi
import Definitions.hex_03.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsSkewOrthonormalBasisAdaptedFiltration
import Theorems.hex_d1.hex_91.Thm_GlobalTheory_SkewBasis_exists_re_orthonormal_adapted
import Theorems.hex_68.hex_80.Thm_GlobalTheory_SkewBasis_trace_im_eq_zero
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_91.hex_a1.Thm_GlobalTheory_RadicalAlg_finrank_fixed
import Theorems.hex_40.hex_7a.Thm_GlobalTheory_RadicalAlg_negAdj_apply
import Theorems.hex_3e.hex_99.Thm_GlobalTheory_RadicalAlg_negAdj_eq_iff
import Theorems.hex_2c.hex_c4.Thm_GlobalTheory_RadicalAlg_negAdj_negAdj
import Theorems.hex_f4.hex_51.Thm_GlobalTheory_RadicalAlg_negAdj_smul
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
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase GlobalTheory.RadCov
noncomputable section
open GlobalTheory GlobalTheory.SkewBasis
open GlobalTheory.RadicalAlg
namespace GlobalTheory.SkewBasis
theorem _root_.solution : ∀ (n d m : ℕ) (ε : Fin n → Bool) (A : ℕ → Submodule ℂ (Matrix (Fin n) (Fin n) ℂ)) (deg : Fin d → ℕ), (∀ c, A (c + 1) ≤ A c) → A m = ⊥ → (∀ c, ∀ X ∈ A c, Formalism.REAL.Jm ε * Xᴴ * Formalism.REAL.Jm ε ∈ A c) → (∀ c, Module.finrank ℂ (A c) = Module.finrank ℂ (A (c + 1)) + Fintype.card {i : Fin d // deg i = c}) → ∃ B : Fin d → Matrix (Fin n) (Fin n) ℂ, (∀ i k, (B i * (B k)ᴴ).trace = if i = k then 1 else 0) ∧ (∀ i, Formalism.REAL.inG ε (B i)) ∧ ∀ c, A c = Submodule.span ℂ (B '' {i | c ≤ deg i}) := by
  intro n d m ε A deg hA hm hstab hd
  classical
  have hσA : ∀ c, ∀ X ∈ A c, negAdj ε X ∈ A c := fun c X hX => by
    rw [negAdj_apply]
    exact (A c).neg_mem (hstab c X hX)
  have hreal : ∀ (r : ℝ) (X : Matrix (Fin n) (Fin n) ℂ), negAdj ε (r • X) = r • negAdj ε X := by
    intro r X
    have e1 : ∀ Z : Matrix (Fin n) (Fin n) ℂ, (r : ℂ) • Z = r • Z := fun Z => by
      ext i j
      simp [Complex.real_smul]
    have e2 : star (r : ℂ) = r := Complex.conj_ofReal r
    rw [← e1, ← e1, negAdj_smul, e2]

  obtain ⟨P, hPmem⟩ : ∃ P : ℕ → Submodule ℝ (Matrix (Fin n) (Fin n) ℂ),
      ∀ c X, X ∈ P c ↔ X ∈ A c ∧ negAdj ε X = X :=
    ⟨fun c =>
      { carrier := {X | X ∈ A c ∧ negAdj ε X = X}
        add_mem' := fun {X Y} hX hY => ⟨(A c).add_mem hX.1 hY.1, by rw [map_add, hX.2, hY.2]⟩
        zero_mem' := ⟨(A c).zero_mem, map_zero _⟩
        smul_mem' := fun r X hX => ⟨(A c).smul_of_tower_mem r hX.1, by rw [hreal, hX.2]⟩ },
      fun c X => Iff.rfl⟩
  have hPdim : ∀ c, Module.finrank ℝ (P c) = Module.finrank ℂ (A c) := fun c =>
    finrank_fixed (negAdj ε) (negAdj_negAdj ε) (negAdj_smul ε) (A c) (hσA c) (P c) (hPmem c)
  have hPle : ∀ c, P (c + 1) ≤ P c := fun c X hX => by
    rw [hPmem] at hX ⊢
    exact ⟨hA c hX.1, hX.2⟩
  have hPm : P m = ⊥ := by
    rw [eq_bot_iff]
    intro X hX
    rw [hPmem, hm] at hX
    rw [Submodule.mem_bot]
    exact (Submodule.mem_bot ℂ).mp hX.1
  have hPd : ∀ c, Module.finrank ℝ (P c) =
      Module.finrank ℝ (P (c + 1)) + Fintype.card {i : Fin d // deg i = c} := fun c => by
    rw [hPdim, hPdim]
    exact hd c
  obtain ⟨B, hBo, hBs⟩ := exists_re_orthonormal_adapted P deg hPle hPm hPd
  have hBP : ∀ c i, c ≤ deg i → B i ∈ P c := by
    intro c i hi
    rw [hBs c]
    exact Submodule.subset_span ⟨i, hi, rfl⟩
  have hBfix : ∀ i, negAdj ε (B i) = B i := fun i => ((hPmem _ _).mp (hBP 0 i (Nat.zero_le _))).2
  refine ⟨B, ?_, ?_, ?_⟩
  · intro i k
    apply Complex.ext
    · rw [hBo i k]
      split_ifs <;> simp
    · rw [trace_im_eq_zero ε (hBfix i) (hBfix k)]
      split_ifs <;> simp
  · intro i
    exact (negAdj_eq_iff ε (B i)).mp (hBfix i)
  · intro c
    have hmem : ∀ Y ∈ P c, Y ∈ Submodule.span ℂ (B '' {i | c ≤ deg i}) := fun Y hY =>
      Submodule.span_le_restrictScalars (R := ℝ) (S := ℂ) (s := B '' {i | c ≤ deg i})
        (by rw [← hBs c]; exact hY)
    apply le_antisymm
    · intro X hX
      have hX1 : X + negAdj ε X ∈ P c := by
        rw [hPmem]
        exact ⟨(A c).add_mem hX (hσA c X hX), by rw [map_add, negAdj_negAdj, add_comm]⟩
      have hX2 : Complex.I • (X - negAdj ε X) ∈ P c := by
        rw [hPmem]
        refine ⟨(A c).smul_mem _ ((A c).sub_mem hX (hσA c X hX)), ?_⟩
        have eI : star Complex.I = -Complex.I := Complex.conj_I
        rw [negAdj_smul, map_sub, negAdj_negAdj, eI, neg_smul, ← smul_neg, neg_sub]
      have hc : -(Complex.I / 2) * Complex.I = (1 / 2 : ℂ) := by
        linear_combination (-1 / 2 : ℂ) * Complex.I_mul_I
      have hdec : X = (1 / 2 : ℂ) • (X + negAdj ε X) + (-(Complex.I / 2)) • (Complex.I • (X - negAdj ε X)) := by
        rw [smul_smul, hc]
        module
      rw [hdec]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (hmem _ hX1)) (Submodule.smul_mem _ _ (hmem _ hX2))
    · rw [Submodule.span_le]
      rintro _ ⟨i, hi, rfl⟩
      exact ((hPmem _ _).mp (hBP c i hi)).1
end GlobalTheory.SkewBasis
