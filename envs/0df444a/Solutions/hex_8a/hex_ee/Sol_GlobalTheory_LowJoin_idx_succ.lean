-- Prove2me | solution 1 for GlobalTheory.LowJoin.idx_succ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-10T08:48:18.286412+00:00
-- url     : https://prove2.me/submissions/b7c8421c-399d-42d9-bb3e-0d84386c7980

import Mathlib
import Definitions.hex_3b.hex_86.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_EntryAgree
import Definitions.hex_48.hex_11.Def_Formalism_LocalToGlobal_Columns_ChainTw
import Definitions.hex_65.hex_99.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LatticeClasses
import Definitions.hex_b7.hex_19.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsConjReferenceChartIndex
import Definitions.hex_73.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ParahoricLevelsCharactersDoubleCosetsAgreeRationStatement
import Definitions.hex_3b.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TwistParahoricChainLastStepsAgreeColumnsStatement
import Definitions.hex_ce.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsUniqueCompletionMatrixOfRationalTwistAutStatement
import Definitions.hex_6a.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FirstStepCompletionRepresentativesEqOneStatement
import Definitions.hex_4b.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CompletionRepresentativeMemPreviousIndexSetStatement
import Definitions.hex_62.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_EqOfSameDoubleCosetCompletionRowRepresentativesStatement
import Definitions.hex_59.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CompletionRepresentativesNormalFormModUnipotentStatement
import Definitions.hex_e6.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsRationalDoubleCosetRepresentativeBoundsStatement
import Definitions.hex_7f.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsTwistIndexRepresentativeOfBoundsStatement
import Definitions.hex_73.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ContinuousOfCond
import Theorems.hex_f0.hex_1d.Thm_Formalism_BranchingDeterminantCap_VacLev_sharp
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_a4.hex_51.Thm_Formalism_L2_Col_clL_base
import Theorems.hex_7e.hex_fb.Thm_Formalism_L2_Col_twNonVanG
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_0d.hex_df.Thm_Formalism_LT_TorsProof_one_mem
import Theorems.hex_85.hex_4d.Thm_GlobalTheory_Mem_Col2_TC_ChTw_Match_IdxMatch_cosetOne
import Theorems.hex_32.hex_a3.Thm_GlobalTheory_T_unfoldedDatum_ne_zero_iff_doubleCoset
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LowJoin
open NumberField IsDedekindDomain MeasureTheory ValuativeRel Matrix Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.TwBridge
variable {X : Fields} {Pr : Primes X} {R : Ranks} {Ch : Chars X Pr R.m}
  {sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)} {S₀ : Set ℕ} {mu : Tup X.F X.E X.K S₀}
  {cst : LocCst X (rowSG Pr sel mu)} {L : ChIdx X Pr R (QE sel (mu : Chr X.F X.E X.K))} {G : ChGlob X R.m} {s : ℕ}
namespace GlobalTheory.LowJoin
theorem _root_.solution (hX : X.Ok) (hPr : Pr.Ok) (hCh : Ch.Ok) (hsel : IsSel X sel) (hs : cst.sharp = true) (hL : L.Ok Ch sel mu cst G s)
    {j : ℕ} (hj : j < s) (hne : Nonempty (L.β j))
    (h : ∀ P : rowSG Pr sel mu, P.1 ∉ Pr.vGs →
      ∃ γ : AutY X R (j + 1), Bdd Pr (j + 1) P.1 γ ∧ ∃ al : L.β j, FiniteSumNonzeroLargeDepth Ch sel mu cst j P (L.h j al P) γ) :
    Nonempty (L.β (j + 1)) := by
  classical
  choose γ h1 h2 using h
  obtain ⟨al⟩ := hne
  have hB := clL_base hL hX hPr hCh hs
  obtain ⟨b, -⟩ := hL.surj j hj (fun P => if hP : P.1 ∈ Pr.vGs then 1 else γ P hP)
    (fun P hP => by rw [dif_pos hP]; exact one_mem _) (fun P hP => by rw [dif_neg hP]; exact h1 P hP) (fun P => by
      by_cases hP : P.1 ∈ Pr.vGs
      · rw [dif_pos hP]
        exact ⟨al, (GlobalTheory.T.unfoldedDatum_ne_zero_iff_doubleCoset Ch sel mu cst L G s hX hPr hCh hsel hs hL j hj P hP _ _ (hL.stabG j al P hP) (one_mem _)
          (by rw [hs]; exact GlobalTheory.Mem.Col2.TC.ChTw.Match.IdxMatch.cosetOne hX hPr hCh hsel hs hL j (by omega) al P hP)).2
          (twNonVanG G.σ₀ hB hj P hP)⟩
      · rw [dif_neg hP]
        exact h2 P hP)
  exact ⟨b⟩
end GlobalTheory.LowJoin
