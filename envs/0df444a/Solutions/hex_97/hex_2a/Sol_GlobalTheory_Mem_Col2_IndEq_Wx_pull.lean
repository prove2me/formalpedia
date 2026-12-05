-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.IndEq.Wx_pull
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:33:46.25591+00:00
-- url     : https://prove2.me/submissions/280e672e-d3ef-45d7-8086-754c7bc366f1

import Mathlib
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Definitions.hex_a4.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinAlgOfFinite
import Definitions.hex_75.hex_38.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ThetaMovedCosetIndicatorVacuumShape
import Definitions.hex_a1.hex_64.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsLiftHalfLatticeRational
import Definitions.hex_d7.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GmapToAddSubgroup
import Theorems.hex_45.hex_7a.Thm_GlobalTheory_Mem_Col2_IndEq_HV_pullV
import Theorems.hex_9b.hex_09.Thm_GlobalTheory_Mem_Col2_IndEq_pullV_add
import Theorems.hex_c7.hex_a9.Thm_GlobalTheory_Mem_Col2_IndEq_pullV_emb
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.L2.Th1.H GlobalTheory.IndefiniteRowSideFullHecke.JetSumTable GlobalTheory.MomT GlobalTheory.Mem.Col2.JetEx GlobalTheory.MomT.ThShape
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.IndEq
variable {X : Fields} (A : Amb X) {a b : ℕ}
theorem solution (hX : X.Ok) (γ : UF X.E a) (γ' : UF X.E b) (x : HomE X.E a b) (F : VCx X.Tau a b → ℂ) (z : VCx X.Tau a b) :
    Wx A (conjH γ.1 γ'.1 x) (fun v => F (A.pullV a b γ.1 γ'.1 v)) z = Wx A x F (A.pullV a b γ.1 γ'.1 z) := by
  simp only [Wx, opU, alV, alphaQ, Formalism.L2.Th1.H.qOf]
  rw [pullV_add, ← HV_pullV A hX γ γ' z, ← HV_pullV A hX γ γ' (emb A _), pullV_emb]
