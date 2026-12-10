-- Prove2me | solution 1 for GlobalTheory.Mem.SuppOffPlace.swap_finPart_phiE
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-10T04:47:14.571029+00:00
-- url     : https://prove2.me/submissions/3bdee1c8-9847-494a-8bdc-a5eb42b594ed

import Mathlib
import Definitions.hex_c2.hex_87.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NVNeZero
import Definitions.hex_9a.hex_6f.Def_Formalism_LocalToGlobal_Columns_MtHeckeSum
import Definitions.hex_52.hex_94.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_IdemUniq
import Definitions.hex_e3.hex_f1.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_AfsplitB
import Definitions.hex_7d.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeCompatFiniteIsometry
import Definitions.hex_d8.hex_19.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SupportedAtConjPrimeIdempotentOfTrivialOffPlace
import Theorems.hex_4e.hex_b7.Thm_GlobalTheory_Mem_SuppOffPlace_afsplitI_one
import Theorems.hex_9d.hex_32.Thm_Formalism_UG_P_afsplitIE_tmul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.RecTie Formalism.IndefR.Lev Formalism.L2.Rows GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.Col2
open GlobalTheory.Mem.R3.LiftBrg
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.SuppOffPlace
variable {D : D7}
namespace GlobalTheory.Mem.SuppOffPlace
theorem _root_.solution (v : HeightOneSpectrum (𝓞 D.host.F)) :
    swapAE D (finPart D (Formalism.IndefR.Fin.phiE v 1)) = Formalism.UG.P.afsplitEps D.host.E v := by
  rw [Formalism.UG.P.afsplitEps, Algebra.TensorProduct.one_def, Formalism.UG.P.afsplitIE_tmul, afsplitI_one]
  rfl
end GlobalTheory.Mem.SuppOffPlace
