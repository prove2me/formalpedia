-- Prove2me | solution 2 for GlobalTheory.Proof.NarrowJetMoments.ptTab_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T11:52:57.178575+00:00
-- url     : https://prove2.me/submissions/c9be210b-72dc-41ae-ae75-b45c5ddf7019

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_6a.hex_d7.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_ConjReal
import Definitions.hex_24.hex_26.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_JetSumTable
import Definitions.hex_cb.hex_e3.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_StandardKernelAtTorus
import Definitions.hex_46.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemDivsOfMem
import Definitions.hex_03.hex_64.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NarrowJetMoments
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
variable {p : ℕ} [Fact p.Prime]
variable {X : Fields} {a b : ℕ}
theorem solution (ι : X.K →+* ℂ_[p]) (u : X.Tau → ℂ_[p]) :
    (JetSumTable.ptTab ι u : HomE X.E a b → _) = StandardKernelAtTorus.diracMom ι u := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
