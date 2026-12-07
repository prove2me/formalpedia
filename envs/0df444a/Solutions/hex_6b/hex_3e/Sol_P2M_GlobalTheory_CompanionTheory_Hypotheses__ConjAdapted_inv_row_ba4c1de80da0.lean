-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_Hypotheses__ConjAdapted_inv_row_ba4c1de80da0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:41:06.108566+00:00
-- url     : https://prove2.me/submissions/aa22a0e0-fec7-40d4-a1eb-5a8cae9d707c

import Mathlib
import Definitions.hex_9d.hex_87.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_FiniteDimensionalOfSlices
import Definitions.hex_a2.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsBlockEmb
import Definitions.hex_02.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsSmoothAutomorphicFunctionTranslateAtRealPlace
import Definitions.hex_11.hex_c3.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ConjugatedMatrixUnitEntries
import Theorems.hex_f2.hex_fc.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__ConjAdapted_rev_outer_b77b17b0f10d
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_d8.hex_95.Thm_Formalism_PairingDivisionLocalBalance_GeV_one
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_f2.hex_99.Thm_GlobalTheory_InertParity_Ev_one
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix
open scoped TensorProduct
noncomputable section
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.ConjAdapted
variable {R : Type*} [Ring R] {n m : ℕ} {G W : Matrix (Fin n) (Fin n) R}
namespace GlobalTheory.CompanionTheory.Hypotheses₂.ConjAdapted
theorem _root_.solution (h2 : 2 * m ≤ n) (hG : GramShape m G) (hGW : G * W = 1) (a q : Fin n) (ha : Outer m a)
    (hne : W a q ≠ 0) : a.val + q.val + 1 = n := by
  have hal := a.isLt
  have hout := rev_outer a ha h2
  have hra : (Fin.rev a).val + a.val + 1 = n := by rw [Fin.val_rev]; omega
  have key : (G * W) (Fin.rev a) q = W a q := by
    rw [Matrix.mul_apply, Finset.sum_eq_single a]
    · rw [hG.one _ _ hout hra, one_mul]
    · intro b _ hb
      have hz : G (Fin.rev a) b = 0 := by
        by_contra hc
        have h3 := hG.out _ _ hout hc
        apply hb
        apply Fin.ext
        rw [Fin.val_rev] at h3
        omega
      rw [hz, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ a) h
  rw [hGW] at key
  rw [← key] at hne
  by_contra hcon
  apply hne
  apply Matrix.one_apply_ne
  intro h
  apply hcon
  rw [← h, Fin.val_rev]
  omega
end GlobalTheory.CompanionTheory.Hypotheses₂.ConjAdapted
