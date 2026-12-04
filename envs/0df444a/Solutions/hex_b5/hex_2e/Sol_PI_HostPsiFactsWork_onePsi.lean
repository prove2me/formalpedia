-- Prove2me | solution 1 for PI.HostPsiFactsWork.onePsi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T10:07:18.056506+00:00
-- url     : https://prove2.me/submissions/8e40fbfd-191b-40cb-8b03-54972b921232

import Definitions.hex_05.hex_3c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CMTypeEmbeddings_EmbMemCmType
import Definitions.hex_2e.hex_b7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CMTypeEmbeddings_OnePsi
import Theorems.hex_e2.hex_2b.Thm_PI_HostPsiFactsWork_eq_of_cm_of_agree
import Theorems.hex_ef.hex_fd.Thm_PI_HostPsiFactsWork_agree_of_comap
import Theorems.hex_5e.hex_e9.Thm_PI_HostPsiFactsWork_mk_conj_comp
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_0a.hex_5e.Thm_Formalism_FrobeniusOrbits_Final_cmType
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_54.hex_6f.Thm_PI_HostPsiFactsWork_emb_mem_cmType
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv



set_option autoImplicit false
noncomputable section
open NumberField Formalism.L2.Host Formalism.BasicNotions Formalism.FrobeniusOrbits
open PI PI.HostPsiFactsWork
variable {R : Ranks}
open Classical
namespace PI.HostPsiFactsWork
theorem _root_.solution : PI.EtaHostFacts.OnePsi := by
  intro _hc he R H w
  have hcm := H.der.cmType
  have : Algebra.IsAlgebraic H.F H.E := inferInstance
  obtain ⟨w', hw'⟩ := InfinitePlace.comap_surjective (k := H.F) (K := H.E) w

  obtain ⟨φ, hφcm, hφw⟩ : ∃ φ : H.E →+* ℂ, φ ∈ H.cmType ∧
      InfinitePlace.mk φ = w' := by
    by_cases h0 : w'.embedding ∈ H.cmType
    · exact ⟨w'.embedding, h0, InfinitePlace.mk_embedding w'⟩
    · refine ⟨(starRingEnd ℂ).comp w'.embedding, ?_, ?_⟩
      · by_contra h1
        exact h0 ((hcm.1 _).2 h1)
      · rw [mk_conj_comp H, InfinitePlace.mk_embedding]
  obtain ⟨g, hg⟩ := (he R H).1.2 φ
  have hgPsi : g ∈ R.Psi := ((he R H).2 g).1 (hg ▸ hφcm)
  rw [Finset.card_eq_one]
  refine ⟨⟨g, hgPsi⟩, Finset.eq_singleton_iff_unique_mem.2 ⟨?_, ?_⟩⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, aboveInf]
    rw [hg, hφw]
    exact hw'
  · rintro ⟨i, hi⟩ hmem
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, aboveInf] at hmem
    have hagree := agree_of_comap H (H.emb i) φ (by rw [hmem, hφw]; exact hw'.symm)
    have heq := eq_of_cm_of_agree H (H.emb i) φ (emb_mem_cmType H i hi) hφcm hagree
    rw [← hg] at heq
    exact Subtype.ext ((he R H).1.1 heq)
end PI.HostPsiFactsWork
