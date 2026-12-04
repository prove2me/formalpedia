-- Prove2me | solution 1 for GlobalTheory.LvT.Built.IsTerm.exists_local
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T12:54:27.638485+00:00
-- url     : https://prove2.me/submissions/d120c507-111c-4cd9-8b7e-1b7a6ebdd7a8

import Mathlib
import Definitions.hex_ab.hex_34.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_KerIsTerm
import Definitions.hex_4f.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LevelChainSharpColumnValuationOfPointKernelLiftL
import Definitions.hex_54.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ValuationLeOneOfMemZmu
import Definitions.hex_8b.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AbsNormEqOfSplitFactor
import Definitions.hex_46.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HeckeUnit
import Definitions.hex_cc.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ValuationFinOrderApply
import Definitions.hex_82.hex_37.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnfoldingIsGoodCyclotomicInvariantReferenceLatti
import Definitions.hex_60.hex_20.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_VolqExistsPow
import Definitions.hex_6d.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntOfHomAt
import Definitions.hex_21.hex_09.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ValuationLeOneOfPow
import Definitions.hex_29.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_BadPrimeNormPrimeNeLevelPrime
import Theorems.hex_e8.hex_00.Thm_GlobalTheory_LvT_Built_IsTerm_awayAt_of_fnModAt
import Theorems.hex_81.hex_a3.Thm_GlobalTheory_LvT_Built_IsTerm_badPrimeNorm_prime_ne_levelPrime
import Theorems.hex_44.hex_63.Thm_GlobalTheory_LvT_Built_IsTerm_awayAt_locTop
import Theorems.hex_6f.hex_6b.Thm_Formalism_UG_Final_HeckeUnit
import Theorems.hex_09.hex_13.Thm_GlobalTheory_CharVal_natCast_notMem_of_ne
import Theorems.hex_ae.hex_32.Thm_GlobalTheory_ColPeriod_EntQ_entryAtQ
import Theorems.hex_4e.hex_12.Thm_GlobalTheory_ColPeriod_entryAtG
import Theorems.hex_bd.hex_34.Thm_GlobalTheory_ColPeriod_levelPrimes
import Theorems.hex_65.hex_c8.Thm_GlobalTheory_ColPeriod_natCast_notMem_of_ne
import Theorems.hex_c7.hex_0d.Thm_GlobalTheory_ColPeriod_volumeAtQ
import Theorems.hex_99.hex_6f.Thm_GlobalTheory_LastSteps_fnModAt_iff
import Theorems.hex_2c.hex_ea.Thm_GlobalTheory_LastSteps_good_PsiAt
import Theorems.hex_47.hex_27.Thm_GlobalTheory_Mem_Col2_PtAt_mem_ybSet
import Theorems.hex_4e.hex_f1.Thm_GlobalTheory_Mem_Pre_T_prime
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
open GlobalTheory GlobalTheory.LvT GlobalTheory.LvT.Built GlobalTheory.LvT.Built.IsTerm
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV GlobalTheory.Mem.Col2 GlobalTheory.LvT GlobalTheory.LvT.Built
open GlobalTheory.ColPeriod GlobalTheory.IndefiniteRowSideFullHecke.FourierColumnIndicator
variable {X : Fields} {Pr : Primes X} {R : Ranks} {Ch : Chars X Pr R.m}
  {sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)} {S : Set ℕ}
  {mu : Tup X.F X.E X.K S} {cst : LocCst X (rowSG Pr sel mu)} {L : ChIdx X Pr R (QE sel (mu : Chr X.F X.E X.K))}
  {G : ChGlob X R.m} {m2 : ℕ} {u : Pr.Word}
namespace GlobalTheory.LvT.Built.IsTerm
theorem _root_.solution (hX : X.Ok) (hPr : Pr.Ok) (hsel : IsSel X sel) (hS : Pr.T u ∈ S) (hL : L.Ok Ch sel mu cst G m2)
    (hU : MuqUnit cst R u) {i : ℕ} (hi : i < R.m) (b : Idx sel mu L i) (b' : Idx sel mu L (i + 1)) :
    ∃ Φ : rowSG Pr sel mu → Sp X.E (R.N i) → Sp X.E (R.N (i + 1)) → HomE X.E (R.N i) (R.N (i + 1)) → X.K,
      ∀ (p : PtAt R sel mu cst u i) (p' : PtAt R sel mu cst u (i + 1)),
        (∀ x, xiAt Ch sel mu cst L u i b b' p p' x = phiT X.K p.1.1.deco.1 p'.1.1.deco.1 x *
          ∏ P, Φ P ((frsF sel mu p.1.1 P).symm (repY p.1.2)) ((frsF sel mu p'.1.1 P).symm (repY p'.1.2))
            (inFr (frsF sel mu p.1.1 P) (frsF sel mu p'.1.1 P) x)) ∧
        ∀ (P : rowSG Pr sel mu) (w : HeightOneSpectrum (𝓞 X.K)), ((Pr.T u : ℕ) : 𝓞 X.K) ∈ w.asIdeal →
          AwayAt P.1 w cst.B (stdLat X.E _) (stdLat X.E _)
            (Φ P ((frsF sel mu p.1.1 P).symm (repY p.1.2)) ((frsF sel mu p'.1.1 P).symm (repY p'.1.2))) := by
  have hm := hL.hm
  have hq := badPrimeNorm_prime_ne_levelPrime hX hPr hsel hS (mu := mu)
  have hlp := levelPrimes X Pr sel S mu hX hPr hsel
  have heq := fun (P : rowSG Pr sel mu) (w : HeightOneSpectrum (𝓞 X.K)) (hw : ((Pr.T u : ℕ) : 𝓞 X.K) ∈ w.asIdeal)
    (hP : P.1 ∉ Pr.vGs) => EntQ.entryAtQ volumeAtQ X Pr R Ch sel S mu cst L G m2 hL P w hP (hlp P).1
      (natCast_notMem_of_ne (hq P).1 (hPr.T_prime u) (hq P).2 w hw) (hU P w hP hw)
  rcases lt_trichotomy (i + 2) R.m with h | h | h
  · refine ⟨fun P _ _ => XiAt Ch sel mu cst i P (L.h i (b.get (by omega)) P) (L.h (i + 1) (b'.get (by omega)) P),
      fun p p' => ⟨fun x => ?_, fun P w hw => ?_⟩⟩
    · rw [xiAt_entry Ch sel mu cst L h (b.some_get (by omega)).symm (b'.some_get (by omega)).symm]
      rfl
    · by_cases hP : P.1 ∈ Pr.vGs
      · exact awayAt_of_fnModAt (hq P).1 (entryAtG X Pr R Ch sel S mu cst L G m2 hL i (by omega) _ _ P hP (hlp P).1) w
          hL.cst_ok.B_pos
      · exact (heq P w hw hP).1 i (by omega) _ _
  · obtain rfl : i = m2 := by omega
    refine ⟨fun P _ y x => PsiAt Ch sel mu cst i P (L.h i (b.get (by omega)) P) x y, fun p p' => ⟨fun x => ?_, fun P w hw => ?_⟩⟩
    · rw [xiAt_penultimate_eq_xiCpl1 Ch sel mu cst L h (b.some_get (by omega)).symm]
      rfl
    · by_cases hP : P.1 ∈ Pr.vGs
      · exact awayAt_of_fnModAt (hq P).1 ((GlobalTheory.LastSteps.fnModAt_iff _ _ _).2
          (GlobalTheory.LastSteps.good_PsiAt Ch sel mu cst hm P hP (hL.stabG i _ P hP) _)) w hL.cst_ok.B_pos
      · exact (heq P w hw hP).2 _ _
  · obtain rfl : i = m2 + 1 := by omega
    have h1 : m2 + 1 + 1 = R.m := by omega
    refine ⟨fun P y _ x => TopStep.locTop Ch sel mu cst m2 P (castSp X.E (congrArg R.N h1) ∘ₗ x) y,
      fun p p' => ⟨fun x => ?_, fun P w hw => ?_⟩⟩
    · rw [xiAt_last Ch sel mu cst L h1]
      rfl
    · exact awayAt_locTop hX hPr hsel hS hL P w hw h1 p.1.1 (p.mem_ybSet h1)
end GlobalTheory.LvT.Built.IsTerm
