-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.TC.StepZero.ok_forget
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:19:04.492092+00:00
-- url     : https://prove2.me/submissions/7d94f15e-39c6-4c67-8537-b2fba5f9d76c

import Mathlib
import Definitions.hex_8b.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StdLvPr
import Definitions.hex_fb.hex_d9.Def_Formalism_LocalToGlobal_HermitianForms_TiedTwJSym
import Definitions.hex_2b.hex_11.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsForgetsFrames
import Definitions.hex_32.hex_01.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StepZeroClassesBijectiveSameDeco
import Definitions.hex_07.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LvSameZero
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Col2.TC.StepZero
open GlobalTheory.LvT.StartTie
variable {X : Fields} {n : ℕ} {ST SG Q : Finset (HeightOneSpectrum (𝓞 X.E))} {y : Ys X n}
namespace GlobalTheory.Mem.Col2.TC.StepZero
theorem _root_.solution {d : Deco X.E n ST SG} (hc : d.Ok) : (Deco.mk (SG := ∅) d.N d.f (fun w => absurd w.2 (Finset.notMem_empty _))).Ok :=
  { lat := hc.lat, uni := hc.uni, f_add := hc.f_add, f_smul := hc.f_smul, f_off := hc.f_off, f_ne := hc.f_ne,
    be_add := fun w => absurd w.2 (Finset.notMem_empty _)
    be_smul := fun w => absurd w.2 (Finset.notMem_empty _)
    be_off := fun w => absurd w.2 (Finset.notMem_empty _)
    be_surj := fun w => absurd w.2 (Finset.notMem_empty _)
    be_ker := fun w => absurd w.2 (Finset.notMem_empty _) }
end GlobalTheory.Mem.Col2.TC.StepZero
