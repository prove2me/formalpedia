-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.KerRat.sum_low
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T15:21:22.379609+00:00
-- url     : https://prove2.me/submissions/9cc70891-9c17-490d-a91c-fc856aae501b

import Mathlib
import Definitions.hex_eb.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLowerEmbF
import Definitions.hex_ab.hex_34.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_KerIsTerm
import Definitions.hex_86.hex_4f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RightTranslationActionApply
import Definitions.hex_5a.hex_27.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SumFibreEqSumOrbits
import Definitions.hex_0f.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EmbFColZeroMemMram
import Definitions.hex_30.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TilLatticesOfLevel
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Definitions.hex_2f.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_KernelAtPointPenultimateStepFirstCoupledKernel
import Theorems.hex_d5.hex_a7.Thm_GlobalTheory_Mem_Col2_KerRat_sum_step
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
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
namespace GlobalTheory.Mem.Col2.KerRat
theorem _root_.solution {M : Type} [AddCommGroup M] [Module X.K M] {j : ℕ} (hj : j + 1 < R.m) (hF : (chF W sel mu L u j).Ok)
    {i : Fintype (GStep.Cl (r.step j))} (F : GStep.Cl (r.step j) → M)
    (f : ∀ al : L.β j, ChPt (R := R) sel mu u j → M)
    (e : ∀ al q, F ⟨Idx.of al (Nat.lt_of_succ_lt hj), q⟩ =
      f al (GStep.rep (r.step j) ⟨Idx.of al (Nat.lt_of_succ_lt hj), q⟩).1.1)
    (hf : ∀ al (g : FrmG (L.levG j al) (L.levQ j al)) (d : ChPt (R := R) sel mu u j), f al (g • d) = f al d) :
    ∑ c, ((Nat.card (GStep.Stab (r.step j) c) : ℕ) : X.K)⁻¹ • F c =
      ∑ al, ((chF W sel mu L u j).mem al).csOf (hF al) ((chF W sel mu L u j).mem al).outSec (f al) := by
  have hy := ysAt_ys_of_ne (R := R) sel mu cst hj.ne
  exact sum_step (r.step j) (idxEquiv (Nat.lt_of_succ_lt hj)) (chF W sel mu L u j).mem hF (fun _ p => p.1.1)
    (fun _ q => exists_ptAt sel mu cst q) (fun _ g _ => ⟨g, rfl⟩) (fun _ g d e h => ⟨g, StepZero.pt_ext hy h⟩)
    (fun al d => congrArg (fun H : Subgroup (FrmG (L.levG j al) (L.levQ j al)) => Nat.card H)
      (Subgroup.ext fun g => ⟨fun h => congrArg (fun p : PtAt R sel mu cst u j => p.1.1) h, fun h => StepZero.pt_ext hy h⟩)) F f e hf
end GlobalTheory.Mem.Col2.KerRat
