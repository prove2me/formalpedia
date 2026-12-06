-- Prove2me | solution 2 for GlobalTheory.Survey.NumericBoundConstants.conclAtM_of_local
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T01:51:11.82565+00:00
-- url     : https://prove2.me/submissions/306b154f-332a-449e-aaa8-94677108281e

import Mathlib
import Definitions.hex_20.hex_df.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_TheoremZeroOfRefinedInputs
import Definitions.hex_2c.hex_eb.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_PolyConstantLeZBasePowFour
import Definitions.hex_6d.hex_03.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RamifiedDiscriminants_LogQdLeRd
import Definitions.hex_0c.hex_3d.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_PageSupportRows
import Theorems.hex_98.hex_03.Thm_GlobalTheory_Survey_NumericBoundConstants_rhoP_top
import Theorems.hex_c0.hex_4e.Thm_GlobalTheory_Survey_NumericBoundConstants_shareRho_top
import Theorems.hex_32.hex_5b.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_theorem_zero_of_named_inputs


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Gaps.EtaleWeightGaps NumberField IsDedekindDomain Module
open GlobalTheory GlobalTheory.Survey GlobalTheory.Survey.NumericBoundConstants
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ}
variable {X : PJ D B P j} {ka wL wF : WeightFamilies.Wt D j}
namespace GlobalTheory.Survey.NumericBoundConstants
theorem _root_.solution (large₂ : SizeData₂ D) (X : Prov D B P) (K : KAdm) (H : KHyp) (Ch Ah Cq Aq C2 A2 CR CT : ℝ)
    (j : ℕ) (h1 : 1 ≤ j) (h2 : j ≤ D.R.m) (S : Scal B) (ka wL wF : WeightFamilies.Wt D j) (T nP nW : ℕ) (h0 : ℝ)
    (nus : HeightOneSpectrum (𝓞 B.KO) → ℝ)
    (hH : HypC large₂ (X j h1 h2) H C2 A2 CR 0 CT S ka wL wF T nP nW h0 nus)
    (lA : LatAt B j ka) (sA : SupBoundByL2AtWeight large₂ B j ka K.CG K.AG) (mA : LAMwAt large₂ B j ka K.CL K.AL)
    (G : GlobalFamilyData (X j h1 h2) ka wL wF) (Gc PH Prw Pet Pd : ℝ)
    (tW : G.TiedW S Gc Prw) (tTh : G.TiedTh S Gc) (tZ : G.TiedZ S T Gc)
    (tQ : G.TiedQ large₂ S K.CRm T (cc D large₂ C2 A2 CR wL) Ch Ah)
    (dH : DeepHerm (X j h1 h2) ka) (dS : DeepSubMul (X j h1 h2)) (dL : DeepLogD (X j h1 h2) ka Pd)
    (pG : PageGd4 (X j h1 h2) ka large₂ K.CG K.AG Pd)
    (sRd : ShareRd (D := D) (j := j) T G.del ((X j h1 h2).rk ka (B.Mlat j ka)))
    (sRho : ShareRhoT (D := D) (j := j) T G.rz G.rq ((X j h1 h2).rk ka (B.Mlat j ka)))
    (hP : PolyDom4 (j := j) D B large₂ K H C2 A2 CR Ch Ah Cq Aq Gc PH Prw Pet Pd ka)
    (iZ : ∀ la, InContainZ G la S T) (iM : ∀ la, InContainM G la K.CRm T (cc D large₂ C2 A2 CR wL))
    (Qf : ∀ la, LocalPointData G la) (iB : ∀ la, InBasis G la) (iC : ∀ la, (Qf la).InCurve) (iT : ∀ la, (Qf la).InTie S)
    (iL : ∀ la, (Qf la).InLiftC S Gc Prw T) (hHt : Heights Qf Gc PH Prw Pet) :
    ConclAtM large₂ (X j h1 h2) S ka wL wF T nus := by
  intro hj hD
  refine theorem_zero_of_named_inputs large₂ X K H Ch Ah Cq Aq C2 A2 CR CT j h1 h2 S ka wL wF T nP nW h0 nus hH lA sA mA
    (fun h => absurd h (by omega)) G Gc PH Prw Pet Pd Qf tW tTh tZ tQ (fun h => absurd h (by omega)) dH dS dL pG sRd
    (shareRho_top hj tQ sRho) ?_ hP iB iC iT iL iZ iM (fun la y => ⟨fun h => absurd h (by omega), fun _ => hD la y⟩) hHt
  unfold ShareRhoP
  have e : G.rq = 0 := tQ.1.trans (rhoP_top hj _ _ _ _)
  rw [e, Nat.cast_zero]
  positivity
end GlobalTheory.Survey.NumericBoundConstants
