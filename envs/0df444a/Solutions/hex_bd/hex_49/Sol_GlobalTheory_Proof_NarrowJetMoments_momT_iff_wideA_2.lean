-- Prove2me | solution 2 for GlobalTheory.Proof.NarrowJetMoments.momT_iff_wideA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-05T20:43:33.273672+00:00
-- url     : https://prove2.me/submissions/dc3ef8a1-029c-438b-8a7d-45c880859550

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_6a.hex_d7.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_ConjReal
import Definitions.hex_24.hex_26.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_JetSumTable
import Definitions.hex_cb.hex_e3.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_StandardKernelAtTorus
import Definitions.hex_46.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemDivsOfMem
import Definitions.hex_03.hex_64.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NarrowJetMoments
import Theorems.hex_48.hex_cd.Thm_GlobalTheory_Proof_NarrowJetMoments_induces_iff
import Theorems.hex_d3.hex_88.Thm_GlobalTheory_Proof_NarrowJetMoments_clause_iff
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.NarrowJetMoments
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker GlobalTheory.IndefiniteRowSideFullHecke
namespace GlobalTheory.Proof.NarrowJetMoments
theorem _root_.solution : StandardKernelAtTorus.MomT ↔ WideA := by
  refine forall_congr' fun D => forall_congr' fun X => forall_congr' fun s => forall_congr' fun _ => forall_congr' fun _ =>
    forall_congr' fun Pr => forall_congr' fun hPr => forall_congr' fun _ => forall_congr' fun cc => forall_congr' fun δ =>
    forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun B => forall_congr' fun χ => forall_congr' fun cD =>
    forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun u => forall_congr' fun _ => forall_congr' fun p =>
    forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun w => forall_congr' fun ι =>
    imp_congr (induces_iff ι w).symm (exists_congr fun uu => and_congr Iff.rfl ?_)
  refine forall_congr' fun a => forall_congr' fun b => forall_congr' fun _ => forall_congr' fun _ =>
    forall_congr' fun SB => forall_congr' fun Sall => forall_congr' fun hO => forall_congr' fun hS =>
    forall_congr' fun SG => forall_congr' fun SG' => forall_congr' fun d => forall_congr' fun d' =>
    imp_congr Iff.rfl (imp_congr Iff.rfl (forall_congr' fun cA => forall_congr' fun cB' =>
      imp_congr Iff.rfl (imp_congr Iff.rfl ?_)))
  exact (clause_iff (ambOf s B χ cD) Pr u w ι uu SB Sall d d' (fun P hP => (hS P).2 (Or.inr hP)) (hPr.T_prime u).ne_zero
    (fun P hP => (hO P hP).2.2.2.2) cA cB').symm
end GlobalTheory.Proof.NarrowJetMoments
