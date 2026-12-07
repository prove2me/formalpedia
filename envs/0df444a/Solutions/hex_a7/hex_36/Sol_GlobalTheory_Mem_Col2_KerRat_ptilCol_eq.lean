-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.KerRat.ptilCol_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:16:14.988676+00:00
-- url     : https://prove2.me/submissions/bfeee597-d8e6-41f2-be16-eaceebceccaa

import Mathlib
import Definitions.hex_eb.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLowerEmbF
import Definitions.hex_ab.hex_34.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_KerIsTerm
import Definitions.hex_86.hex_4f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RightTranslationActionApply
import Definitions.hex_5a.hex_27.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SumFibreEqSumOrbits
import Definitions.hex_0f.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EmbFColZeroMemMram
import Definitions.hex_30.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TilLatticesOfLevel
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Definitions.hex_2f.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_KernelAtPointPenultimateStepFirstCoupledKernel
import Theorems.hex_d1.hex_d0.Thm_P2M_GlobalTheory_Mem_Col2_KerRat_csOf_apply__cffac2a63ad6
import Theorems.hex_46.hex_5e.Thm_GlobalTheory_Mem_Col2_KerRat_sum_row
import Theorems.hex_ea.hex_15.Thm_GlobalTheory_Mem_Col2_KerRat_colAt_top
import Theorems.hex_44.hex_34.Thm_GlobalTheory_Mem_Col2_KerRat_pair_smul
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_7e.hex_5a.Thm_Formalism_L2_DIV_ChainTie_chain
import Theorems.hex_8c.hex_28.Thm_Formalism_L2_DIV_FirstCols_chain
import Theorems.hex_47.hex_a2.Thm_GlobalTheory_GalTheta_IsTr_trans
import Theorems.hex_23.hex_75.Thm_GlobalTheory_Mem_Col2_KerRat_ptilCol_ev
import Theorems.hex_c5.hex_af.Thm_GlobalTheory_ThetaConj_step
import Theorems.hex_38.hex_4e.Thm_P2M_GlobalTheory_ColPeriod_csOf_apply__a0ff0b31d2a8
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
theorem _root_.solution (hX : X.Ok) (hPr : Pr.Ok) (hW : W.Ok) (hsel : IsSel X sel) (H : TilOk Pr sel mu u) (σ : X.K →+* ℂ)
    (h : ∀ i, i < R.m → ReadsAt X.emb σ hI (kPt W Ch A r rho rho' jet DG) i)
    (h' : ∀ i, i < R.m → EqTarget X.emb (kPt W Ch A r rho rho' jet DG) i) (b0 : ((r.chain rho rho' jet DG).S R.m).β)
    (ext : ∀ b, (stepX Ch sel mu P).G b →* ((r.chain rho rho' jet DG).S R.m).G b0)
    (Hr : ∀ b, Subgroup ((stepX Ch sel mu P).G b))
    (hQ : (PeriodOnStep.perOn (I := r.chain rho rho' jet DG) W Ch sel mu P b0
      (fun _ p => topPt sel mu cst u (tilF sel mu u p.1.1)) ext (star ((Pr.piT u : 𝓞 X.E) : X.E)) Hr).Ok)
    (hM : (mtildeGSD W Ch sel mu P).Ok) (z : (mtildeGSD W Ch sel mu P).EqFun) :
    ((PeriodOnStep.perOn (I := r.chain rho rho' jet DG) W Ch sel mu P b0
      (fun _ p => topPt sel mu cst u (tilF sel mu u p.1.1)) ext (star ((Pr.piT u : 𝓞 X.E) : X.E)) Hr).per X.emb σ hI hQ (W.hc u)).PtilCol
        (fun c => ev X.emb σ (W.hc u) 0 (φ.1 (GStep.rep (r.step 0) c).1.1.deco))
        (PeriodOnStep.rowEmb (I := r.chain rho rho' jet DG) W Ch sel mu P b0 _ ext _ Hr H.2.2 σ z) =
      σ (PtilFF W Ch sel mu P hM u (colMu W Ch sel mu cst L A u m2 b hY P hK hF hL φ).1 z.1) := by
  refine (ptilCol_ev _ hQ h h' (fun _ p => φ.1 p.1.1.deco) _
    (fun c => z.1 (toRow sel mu (GStep.rep (stepX Ch sel mu P) c).1.1)) fun _ => rfl).trans (congrArg σ ?_)
  refine Eq.trans ?_ ((sum_row W Ch P H.2.2 hM (i := PerIn.clFin _ hQ)
    (fun d => pairBK W.sgTrue (brC W u ((colMu W Ch sel mu cst L A u m2 b hY P hK hF hL φ).1 d)) (z.1 d))
    (pair_smul W Ch hW _ z)).trans ?_)
  · refine Finset.sum_congr rfl fun c _ => congrArg _ ?_
    rw [← colAt_top W Ch A r rho rho' jet DG hI hK hF hL φ hX hPr hsel H b0]
    rfl
  · refine Eq.trans ?_ (csOf_apply₂ (mtildeGSD W Ch sel mu P) hM _ _ _ _).symm
    rfl
end GlobalTheory.Mem.Col2.KerRat
