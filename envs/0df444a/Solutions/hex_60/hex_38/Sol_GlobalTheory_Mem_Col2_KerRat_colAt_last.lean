-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.KerRat.colAt_last
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:19:13.56374+00:00
-- url     : https://prove2.me/submissions/b94364ec-4453-41a4-a427-8f767cc6df0e

import Mathlib
import Definitions.hex_eb.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLowerEmbF
import Definitions.hex_ab.hex_34.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_KerIsTerm
import Definitions.hex_86.hex_4f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RightTranslationActionApply
import Definitions.hex_5a.hex_27.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SumFibreEqSumOrbits
import Definitions.hex_0f.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EmbFColZeroMemMram
import Definitions.hex_30.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TilLatticesOfLevel
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Definitions.hex_2f.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_KernelAtPointPenultimateStepFirstCoupledKernel
import Theorems.hex_33.hex_3f.Thm_GlobalTheory_Mem_Col2_KerRat_colAt_succ
import Theorems.hex_7e.hex_5a.Thm_Formalism_L2_DIV_ChainTie_chain
import Theorems.hex_8c.hex_28.Thm_Formalism_L2_DIV_FirstCols_chain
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
theorem _root_.solution {j : ℕ} (e : j = m2 + 1 + 1) (h : j = R.m) (b' : Idx sel mu L j) (p' : PtAt R sel mu cst u j) :
    colAt W Ch A r rho rho' jet DG hI φ j b' p' =
      ∑ c ∈ @Finset.univ (GStep.Cl (r.step (m2 + 1))) ((r.chain rho rho' jet DG).clFin hI (m2 + 1)),
        ((Nat.card (GStep.Stab (r.step (m2 + 1)) c) : ℕ) : X.K)⁻¹ •
          KerT.ker W Ch sel mu cst A u (m2 + 1) j (GStep.rep _ c).1.1.deco.1.N (frsF sel mu (GStep.rep _ c).1.1)
            p'.1.1.deco.1.N (frsF sel mu p'.1.1) (xiOver Ch sel mu cst m2 h (GStep.rep _ c).1.1 (GStep.rep _ c).1.2 p'.1.1)
            (colAt W Ch A r rho rho' jet DG hI φ (m2 + 1) c.1 (GStep.rep _ c)) := by
  subst e
  rw [colAt_succ]
  refine Finset.sum_congr rfl fun c _ => congrArg _ ?_
  rw [← xiAt_last Ch sel mu cst L (b := c.1) (b' := b') h]
  rfl
end GlobalTheory.Mem.Col2.KerRat
