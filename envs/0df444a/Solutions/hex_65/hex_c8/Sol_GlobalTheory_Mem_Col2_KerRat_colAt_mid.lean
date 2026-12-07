-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.KerRat.colAt_mid
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:11:13.660542+00:00
-- url     : https://prove2.me/submissions/7ccb82ad-c13d-442e-88b7-3b3375ba9f84

import Mathlib
import Definitions.hex_eb.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLowerEmbF
import Definitions.hex_ab.hex_34.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_KerIsTerm
import Definitions.hex_86.hex_4f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RightTranslationActionApply
import Definitions.hex_5a.hex_27.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SumFibreEqSumOrbits
import Definitions.hex_0f.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EmbFColZeroMemMram
import Definitions.hex_30.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TilLatticesOfLevel
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Definitions.hex_2f.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_KernelAtPointPenultimateStepFirstCoupledKernel
import Theorems.hex_59.hex_ee.Thm_GlobalTheory_Mem_Col2_KerRat_eqFun_sum
import Theorems.hex_27.hex_64.Thm_GlobalTheory_Mem_Col2_KerRat_kernelAtPoint_penultimateStep_firstCoupledKernel
import Theorems.hex_93.hex_13.Thm_GlobalTheory_Mem_Col2_KerRat_sum_low
import Theorems.hex_33.hex_3f.Thm_GlobalTheory_Mem_Col2_KerRat_colAt_succ
import Theorems.hex_81.hex_a8.Thm_GlobalTheory_Mem_Col2_KerRat_colAt_low
import Theorems.hex_c7.hex_01.Thm_Formalism_L2_Col_BiPair_term_smul
import Theorems.hex_65.hex_08.Thm_Formalism_L2_Col_ClsKer_term_smul
import Theorems.hex_7e.hex_5a.Thm_Formalism_L2_DIV_ChainTie_chain
import Theorems.hex_8c.hex_28.Thm_Formalism_L2_DIV_FirstCols_chain
import Theorems.hex_47.hex_a2.Thm_GlobalTheory_GalTheta_IsTr_trans
import Theorems.hex_f0.hex_54.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_hm
import Theorems.hex_c5.hex_af.Thm_GlobalTheory_ThetaConj_step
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
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.KerRat
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Forms Formalism.L2.Ker GlobalTheory.Mem.Col2 GlobalTheory.TopStep GlobalTheory.GO
open GlobalTheory.LvT.Built (kAt)
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
  {sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)} {S : Set ℕ}
  {mu : Tup X.F X.E X.K S} {cst : LocCst X (rowSG Pr sel mu)} {L : ChIdx X Pr R (QE sel (mu : Chr X.F X.E X.K))}
  (A : Amb X) {G : ChGlob X R.m} {m2 : ℕ} (u : Pr.Word)
variable (Tp : TopLev X Pr R (QE sel (mu : Chr X.F X.E X.K)))
variable {u Tp} (r : Reps sel mu cst L u Tp)
variable (rho : ∀ i, (r.step i).Cl → ℂ) (rho' : ∀ i, (r.step (i + 1)).Cl → ℂ)
  (jet : ∀ i, (r.step i).Cl → (r.step (i + 1)).Cl → (Pol ℂ X.Tau (R.N i) →ₗ[ℂ] Pol ℂ X.Tau (R.N (i + 1)))) (DG : ℕ)
variable (hI : (r.chain rho rho' jet DG).Ok)
variable {b : L.β (m2 + 1)} {hY : YbHyp (R := R) sel mu cst L u m2 b} {P : LevFam X.E X.K R.r Pr.vGs}
  (hK : KerEquivC W Ch sel mu cst L A u m2 b hY P) (hF : ∀ j, (chF W sel mu L u j).Ok) (hL : L.Ok Ch sel mu cst G m2)
  (φ : MfV W Ch u)
namespace GlobalTheory.Mem.Col2.KerRat
theorem _root_.solution (b' : Idx sel mu L (m2 + 1)) (p : PtAt R sel mu cst u (m2 + 1)) (h) :
    colAt W Ch A r rho rho' jet DG hI φ (m2 + 1) b' p = (midForm W Ch A hK hF hL φ).1 ⟨p.1, h⟩ := by
  have hm := hL.hm
  rw [colAt_succ]
  refine (sum_low (M := VV X.K (W.lamTrue u (m2 + 1))) W r (by omega) (hF m2)
    (fun c => kAt W Ch sel mu cst L A u m2 c.1 b' (GStep.rep _ c) p (colAt W Ch A r rho rho' jet DG hI φ m2 c.1 (GStep.rep _ c)))
    (fun a d => (cplKer1 ((chKerC W Ch sel mu cst L A u m2 b hY P hK).cp a)).k d ⟨p.1, h⟩
      (((chKerC W Ch sel mu cst L A u m2 b hY P hK).kk.colTo hF m2 (startC hL u φ) a).1 d)) (fun a q => ?_)
      fun a g d => ClsKer.term_smul (cplKer1 ((chKerC W Ch sel mu cst L A u m2 b hY P hK).cp a))
        ((chKerC W Ch sel mu cst L A u m2 b hY P hK).kk.colTo hF m2 (startC hL u φ) a) g d ⟨p.1, h⟩).trans ?_
  · rw [← colAt_low W Ch A r rho rho' jet DG hI hK hF hL φ le_rfl]
    exact LinearMap.congr_fun (kernelAtPoint_penultimateStep_firstCoupledKernel W Ch A u hL a b' _ p) _
  · refine Eq.trans ?_ (eqFun_sum (cplGSD (midGSD W sel mu L u m2 b) (ybCpl W sel mu cst L u m2 b hY)) _ _).symm
    rfl
end GlobalTheory.Mem.Col2.KerRat
