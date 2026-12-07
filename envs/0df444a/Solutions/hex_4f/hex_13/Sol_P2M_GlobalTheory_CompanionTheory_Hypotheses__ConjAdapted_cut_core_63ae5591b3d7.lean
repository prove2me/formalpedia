-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_Hypotheses__ConjAdapted_cut_core_63ae5591b3d7
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:54:04.427438+00:00
-- url     : https://prove2.me/submissions/48d00c21-fd7c-455e-bf02-0ed9c927d470

import Mathlib
import Definitions.hex_9d.hex_87.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_FiniteDimensionalOfSlices
import Definitions.hex_a2.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsBlockEmb
import Definitions.hex_02.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsSmoothAutomorphicFunctionTranslateAtRealPlace
import Definitions.hex_11.hex_c3.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ConjugatedMatrixUnitEntries
import Theorems.hex_6b.hex_3e.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__ConjAdapted_inv_row_ba4c1de80da0
import Theorems.hex_16.hex_7f.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__ConjAdapted_inv_col_84436fb6bf84
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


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
theorem _root_.solution {l d : ℕ} (hlm : l + d ≤ m) (h2 : 2 * m ≤ n) (hG : GramShape m G) (hGW : G * W = 1) (hWG : W * G = 1)
    (p q a b : Fin n) (hpq : ∃ e : ℕ, (e = l ∨ e = l + d ∨ e + l + d = n ∨ e + l = n) ∧ p.val < e ∧ e ≤ q.val)
    (hne : W a q * G p b ≠ 0) :
    ∃ e : ℕ, (e = l ∨ e = l + d ∨ e + l + d = n ∨ e + l = n) ∧ a.val < e ∧ e ≤ b.val := by
  obtain ⟨e, he, hpe, heq⟩ := hpq
  have hWne : W a q ≠ 0 := left_ne_zero_of_mul hne
  have hGne : G p b ≠ 0 := right_ne_zero_of_mul hne
  have hql := q.isLt
  refine ⟨n - e, ?_, ?_, ?_⟩
  · omega
  · by_cases hq : Outer m q
    · have h3 := inv_col h2 hG hWG a q hq hWne
      omega
    · have ha : ¬ Outer m a := fun ha => hq (by
        have h3 := inv_row h2 hG hGW a q ha hWne
        unfold Outer at ha ⊢
        omega)
      unfold Outer at hq ha
      omega
  · by_cases hp : Outer m p
    · have h3 := hG.out p b hp hGne
      omega
    · have hb : ¬ Outer m b := hG.mid p b hp hGne
      unfold Outer at hp hb
      omega
end GlobalTheory.CompanionTheory.Hypotheses₂.ConjAdapted
