-- Prove2me | solution 2 for GlobalTheory.Proof.NarrowJetMoments.narrowB_of_momT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-05T19:47:39.715548+00:00
-- url     : https://prove2.me/submissions/b8785ea7-d9f4-4477-be89-29ed7d85d60e

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_6a.hex_d7.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_ConjReal
import Definitions.hex_24.hex_26.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_JetSumTable
import Definitions.hex_cb.hex_e3.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_StandardKernelAtTorus
import Definitions.hex_46.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemDivsOfMem
import Definitions.hex_03.hex_64.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NarrowJetMoments
import Theorems.hex_5a.hex_55.Thm_GlobalTheory_Proof_NarrowJetMoments_coprime_qOf
import Theorems.hex_38.hex_55.Thm_GlobalTheory_Proof_NarrowJetMoments_offT_rowSG
import Theorems.hex_71.hex_8e.Thm_GlobalTheory_Proof_NarrowJetMoments_mem_Sall
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add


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
theorem _root_.solution (h : StandardKernelAtTorus.MomT) : NarrowB := by
  intro D hD H s cc δ B χ cD ⟨hs, _, h1, h2, h3, h4⟩ u _ hcc w ι hι
  obtain ⟨un, hun, hM⟩ := h H D.X s hs hD.fields D.Pr hD.primes hD.cond cc δ h1 h2 B χ cD h3 h4 u hcc _ rfl w ι hι
  refine ⟨un, hun, fun sel S mu cst hsel hS hc i b _ hb SG SG' d d' hd hd' => ?_⟩
  have hev : ∀ j, Even (D.R.N j) := fun j => D.R.k_even.add ((D.R.t_odd.add_one).mul_left j)
  have hO := offT_rowSG hD s u _ hsel hS hc
  have hcop : Nat.Coprime (∏ P : rowSG D.Pr sel mu, qOf P.1) (D.Pr.T u) :=
    Nat.Coprime.prod_left fun P _ => coprime_qOf (hD.primes.T_prime u) P.1 (hO P.1 P.2).2.2.2.2
  exact hM _ b (hev i) (hb ▸ hev (i + 1)) _ _ hO (mem_Sall sel mu u) SG SG' d d' hd hd' _ _ (hcop.pow_left _) (hcop.pow_left _)
end GlobalTheory.Proof.NarrowJetMoments
