-- Prove2me | solution 1 for GlobalTheory.TopStep.locTop_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T00:20:29.039543+00:00
-- url     : https://prove2.me/submissions/b8609b88-f225-4663-a313-9cfbf7c57de7

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_df.hex_2d.Def_Formalism_LocalToGlobal_Columns_RowFormsLemmas
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_8f.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_RedPEqZeroOfDiv
import Definitions.hex_3d.hex_d2.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_RedPDivOfUnit
import Definitions.hex_5f.hex_57.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsSmulOfDecoEq
import Definitions.hex_6d.hex_8f.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_IntegralGLSuccEmbeddingMemParahoricTimesPrincipa
import Theorems.hex_6f.hex_0a.Thm_GlobalTheory_TopStep_locTop_supp
import Theorems.hex_52.hex_4e.Thm_GlobalTheory_TopStep_locTop_congr
import Theorems.hex_87.hex_a8.Thm_GlobalTheory_TopStep_intAt_div_of_redP
import Theorems.hex_51.hex_43.Thm_GlobalTheory_TopStep_intAt_sub
import Theorems.hex_cd.hex_3c.Thm_GlobalTheory_TopStep_redV_redGL
import Theorems.hex_7d.hex_ca.Thm_GlobalTheory_TopStep_reduction_sub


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
theorem _root_.solution (hm : R.m = m2 + 2) (hc : cst.Ok) {P : rowSG Pr sel mu} (hP : P.1 ∈ Pr.vGs)
    (hq : ((qOf P.1 : ℕ) : 𝓞 X.E) ∉ P.1.asIdeal ^ 2) (κ : GLint X.E (R.N R.m) P.1) (hκ : redGL _ P.1 κ = 1)
    (y : HomE X.E (R.N (m2 + 1)) (R.N R.m)) {y' : Sp X.E (R.N (m2 + 1))} (hy' : ∀ i, IntAt P.1 ((qOf P.1 : X.E) * y' i)) :
    locTop Ch sel mu cst m2 P (κ.1.toLinearMap ∘ₗ y) y' = locTop Ch sel mu cst m2 P y y' := by
  by_cases hy : ∀ s, y (Pi.single s 1) ∈ stdAt X.E (R.N R.m) P.1
  · refine locTop_congr hm hc hP hy' fun s l => ?_
    have h1 := mem_stdAt.1 (glint_mem κ (hy s)) l
    have h2 := mem_stdAt.1 (hy s) l
    refine ⟨h1, h2, intAt_div_of_redP hq (intAt_sub h1 h2) ?_⟩
    have h3 := congrFun (redV_redGL κ (hy s)) l
    rw [hκ, Units.val_one, Matrix.one_mulVec] at h3
    exact (reduction_sub h1 h2).trans (sub_eq_zero.2 h3)
  · have h1 : locTop Ch sel mu cst m2 P y y' = 0 := by
      by_contra h
      exact hy (locTop_supp hm hP h)
    have h2 : locTop Ch sel mu cst m2 P (κ.1.toLinearMap ∘ₗ y) y' = 0 := by
      by_contra h
      exact hy fun s => (κ.2 _).1 (locTop_supp hm hP h s)
    rw [h1, h2]
end GlobalTheory.TopStep
