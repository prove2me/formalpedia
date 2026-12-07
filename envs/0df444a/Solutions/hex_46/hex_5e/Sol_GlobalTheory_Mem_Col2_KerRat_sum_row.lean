-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.KerRat.sum_row
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T15:21:10.102615+00:00
-- url     : https://prove2.me/submissions/f1d9707e-d141-404e-bf83-e2f263f48110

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
import Theorems.hex_47.hex_a2.Thm_GlobalTheory_GalTheta_IsTr_trans
import Theorems.hex_7e.hex_6b.Thm_GlobalTheory_LvT_Shared_refl
import Theorems.hex_38.hex_ce.Thm_GlobalTheory_Mem_Col2_card_stabilizer_toRow
import Theorems.hex_60.hex_b4.Thm_GlobalTheory_Mem_Col2_exists_toRowG_smul
import Theorems.hex_92.hex_15.Thm_GlobalTheory_Mem_Col2_toRow_smul
import Theorems.hex_d8.hex_b4.Thm_GlobalTheory_Mem_Col2_toRow_surjective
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
theorem _root_.solution {M : Type} [AddCommGroup M] [Module X.K M] (P : LevFam X.E X.K R.r Pr.vGs)
    (hd : Disjoint Pr.vGs (QE sel (mu : Chr X.F X.E X.K))) (hM : (mtildeGSD W Ch sel mu P).Ok)
    {i : Fintype (GStep.Cl (stepX Ch sel mu P))} (f : RowPt Pr R sel mu → M)
    (hf : ∀ (g : (mtildeGSD W Ch sel mu P).G) (d : (mtildeGSD W Ch sel mu P).D), f (g • d) = f d) :
    ∑ c, ((Nat.card (GStep.Stab (stepX Ch sel mu P) c) : ℕ) : X.K)⁻¹ • f (toRow sel mu (GStep.rep (stepX Ch sel mu P) c).1.1) =
      (mtildeGSD W Ch sel mu P).csOf hM (GSD.outSec _) f := by
  have hy : ∀ N, (Ys.triv X (R.N R.m - 1)).ys N = {∅} := fun _ => rfl
  refine (sum_step (stepX Ch sel mu P) (Equiv.refl Unit) (fun _ => mtildeGSD W Ch sel mu P) (fun _ => hM)
    (fun _ p => toRow sel mu p.1.1) (fun _ q => ?_) (fun _ g d => ⟨toRowG Ch sel mu P g, toRow_smul Ch sel mu P g d.1.1⟩)
    (fun _ g d e h => ?_) (fun _ d => ?_) _ (fun _ => f) (fun _ _ => rfl) fun _ => hf).trans (Fintype.sum_unique _)
  · obtain ⟨p, rfl⟩ := toRow_surjective sel mu q
    exact ⟨trivPt X _ _ _ _ p, rfl⟩
  · obtain ⟨g, -, h⟩ := exists_toRowG_smul Ch sel mu P hd g d.1.1 e.1.1 h
    exact ⟨g, StepZero.pt_ext hy h⟩
  · refine Eq.trans ?_ (card_stabilizer_toRow Ch sel mu P hd d.1.1)
    exact congrArg (fun H : Subgroup (FrmG (rowTyG Ch P) (levQX R sel mu)) => Nat.card H)
      (Subgroup.ext fun g => ⟨fun h => congrArg (fun p : (stepX Ch sel mu P).D () => p.1.1) h, fun h => StepZero.pt_ext hy h⟩)
end GlobalTheory.Mem.Col2.KerRat
