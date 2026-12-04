-- Prove2me | solution 1 for GlobalTheory.TopStep.locTop_supp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T23:43:17.84471+00:00
-- url     : https://prove2.me/submissions/10c5f423-62b9-4252-a190-60e2ef71fcb3

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_df.hex_2d.Def_Formalism_LocalToGlobal_Columns_RowFormsLemmas
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_8f.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_RedPEqZeroOfDiv
import Definitions.hex_3d.hex_d2.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_RedPDivOfUnit
import Definitions.hex_5f.hex_57.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsSmulOfDecoEq
import Definitions.hex_6d.hex_8f.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_IntegralGLSuccEmbeddingMemParahoricTimesPrincipa
import Theorems.hex_dd.hex_c4.Thm_GlobalTheory_TopStep_atNL_last
import Theorems.hex_35.hex_2d.Thm_GlobalTheory_TopStep_cond_of_ite_ne_zero
import Theorems.hex_5d.hex_f0.Thm_GlobalTheory_TopStep_entB_top
import Theorems.hex_7e.hex_65.Thm_GlobalTheory_TopStep_rank_add_mul_eq_penultimate_rank
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker
noncomputable section
open GlobalTheory GlobalTheory.TopStep
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ}
  (mu : Tup X.F X.E X.K S) (cst : LocCst X (rowSG Pr sel mu))
variable {u : Pr.Word} {m2 : ℕ} (T : ChTh W sel mu u m2)
variable {Ch sel mu cst}
namespace GlobalTheory.TopStep
theorem _root_.solution (hm : R.m = m2 + 2) {P : rowSG Pr sel mu} (hP : P.1 ∈ Pr.vGs) {y : HomE X.E (R.N (m2 + 1)) (R.N R.m)}
    {y' : Sp X.E (R.N (m2 + 1))} (h : locTop Ch sel mu cst m2 P y y' ≠ 0) (s : Fin (R.N (m2 + 1))) :
    y (Pi.single s 1) ∈ stdAt X.E (R.N R.m) P.1 := by
  obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 h
  refine (mem_stdAt_succ (N_m_succ R)).2 ⟨mem_stdAt.2 fun i => ?_, ?_⟩
  · have key : IntAt P.1 (LocE.entB (qOf P.1) R.k (cOf R (m2 + 1)) (R.N (m2 + 1)) 0 (R.N R.m - 1) (fun i => i + 1) (fun i => i + 1)
        (prXp X.E R ∘ₗ y ∘ₗ LinearMap.funLeft X.E X.E (Fin.castAdd (cOf R (m2 + 1)))) i.1 s.1) := by
      unfold PhiTop at h1
      rw [if_pos hP] at h1
      split_ifs at h1
      · exact (cond_of_ite_ne_zero h1).1 i.1 s.1 i.2 (by rw [rank_add_mul_eq_penultimate_rank hm]; exact s.2)
      · exact (cond_of_ite_ne_zero h1).1 i.1 s.1 i.2 (by rw [rank_add_mul_eq_penultimate_rank hm]; exact s.2)
    rw [entB_top hm, dif_pos ⟨i.2, s.2⟩] at key
    exact key
  · unfold ftY at h2
    rw [if_pos hP] at h2
    have := cond_of_ite_ne_zero h2 s
    rwa [LinearMap.comp_apply, atNL_last] at this
end GlobalTheory.TopStep
