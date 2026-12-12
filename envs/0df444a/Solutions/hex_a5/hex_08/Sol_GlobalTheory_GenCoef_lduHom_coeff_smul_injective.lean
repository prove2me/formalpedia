-- Prove2me | solution 1 for GlobalTheory.GenCoef.lduHom_coeff_smul_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T11:45:12.683154+00:00
-- url     : https://prove2.me/submissions/9fa5d196-f0fd-494d-8c69-9784f89097af

import Mathlib
import Definitions.hex_57.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RowSubst
import Definitions.hex_f2.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericGaussFactorisationCoeffSmulInjective
import Theorems.hex_45.hex_43.Thm_GlobalTheory_GenCoef_LduLead_image_monomial_lead
import Theorems.hex_e6.hex_ed.Thm_GlobalTheory_GenCoef_LduLead_leadExp_injective
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_3c.hex_10.Thm_Formalism_FourierDecayAlt_P_Mx3_ord
import Theorems.hex_48.hex_81.Thm_Formalism_FourierDecayAlt_P_Mx4_ord
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_f9.hex_6c.Thm_Formalism_L2_NT_IsTeich_injective
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_c8.hex_a4.Thm_Formalism_MainNotions_PlaneGram_TwistData_Good_monomial
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_11.hex_64.Thm_GlobalTheory_Frames_Model_FrameRing_injective
import Theorems.hex_65.hex_45.Thm_GlobalTheory_IndefiniteRowSideFullHecke_TameGeneratorWindow_TameDistinct_injective
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_13.hex_16.Thm_GlobalTheory_Mem_Th_RecFun_RowIsom_injective
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_1f.hex_71.Thm_GlobalTheory_SeriesTie_Faithful_injective
import Theorems.hex_fe.hex_f5.Thm_GlobalTheory_UnifCompare_injective
import Theorems.hex_88.hex_25.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_FormulaFAux_hc1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPolynomial Formalism.GradedWeylDivisibility GlobalTheory.GenCoef
open GlobalTheory GlobalTheory.GenCoef
open LduLead
namespace GlobalTheory.GenCoef
theorem _root_.solution : ∀ (O : Type) [CommRing O] (N : ℕ) (M : Type) [AddCommGroup M] [Module O M]
    (s : Finset (Fin N × Fin N →₀ ℕ)) (c : (Fin N × Fin N →₀ ℕ) → M),
    (∀ n, ∑ m ∈ s, (lduHom O N (monomial m 1)).coeff n • c m = 0) → ∀ m ∈ s, c m = 0 := by
  intro O _ N M _ _ s c H
  rcases subsingleton_or_nontrivial O with hO | hO
  · intro m _
    rw [← one_smul O (c m), Subsingleton.elim (1 : O) 0, zero_smul]
  classical
  by_contra hne
  push_neg at hne
  obtain ⟨m1, hm1, hc1⟩ := hne
  have hT : (s.filter fun m => c m ≠ 0).Nonempty := ⟨m1, Finset.mem_filter.2 ⟨hm1, hc1⟩⟩
  obtain ⟨m0, hm0, hmax⟩ := Finset.exists_max_image _ (fun m => (ord N).toSyn (leadExp N m)) hT
  rw [Finset.mem_filter] at hm0
  have e := H (leadExp N m0)
  rw [Finset.sum_eq_single m0] at e
  · obtain ⟨h1, h2⟩ := image_monomial_lead O N m0
    rw [← h1, h2.coeff_degree, one_smul] at e
    exact hm0.2 e
  · intro m hm hmm
    by_cases hcm : c m = 0
    · rw [hcm, smul_zero]
    · have hle := hmax m (Finset.mem_filter.2 ⟨hm, hcm⟩)
      have hlt : (ord N).toSyn (leadExp N m) < (ord N).toSyn (leadExp N m0) :=
        lt_of_le_of_ne hle fun h' => hmm (leadExp_injective N ((ord N).toSyn.injective h'))
      rw [MonomialOrder.coeff_eq_zero_of_lt (by rw [(image_monomial_lead O N m).1]; exact hlt), zero_smul]
  · intro h; exact absurd hm0.1 h
end GlobalTheory.GenCoef
