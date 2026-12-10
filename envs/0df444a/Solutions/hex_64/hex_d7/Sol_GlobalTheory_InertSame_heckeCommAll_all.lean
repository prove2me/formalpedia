-- Prove2me | solution 1 for GlobalTheory.InertSame.heckeCommAll_all
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-10T09:18:39.462845+00:00
-- url     : https://prove2.me/submissions/0bc5252d-04c0-4a18-8845-556a554ac4fd

import Mathlib
import Definitions.hex_34.hex_80.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FieldValuesMemFixedField
import Definitions.hex_98.hex_f3.Def_Formalism_LocalToGlobal_Columns_PathCountSymmetricHolds
import Definitions.hex_95.hex_1c.Def_Formalism_LocalToGlobal_Columns_HeckeInertComm
import Definitions.hex_b7.hex_94.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLocalUnitaryExchangeUnimodularLatticesInerStatement
import Definitions.hex_2b.hex_50.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InertPathCardCommLatticePathsStatement
import Definitions.hex_d6.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RowsLiftsHeckeOperatorsCommute
import Theorems.hex_fe.hex_d6.Thm_GlobalTheory_InertSame_heckeI_comm_same
import Theorems.hex_80.hex_24.Thm_Formalism_L2_Col_InertOff_ne_of_mem
import Theorems.hex_f5.hex_eb.Thm_Formalism_L2_Col_SplitOff_ne_of_mem
import Theorems.hex_c6.hex_bf.Thm_Formalism_L2_Col_heckeCommAll_of_same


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
open Formalism.L2.Col Formalism.HermitianLatticesTheory
open GlobalTheory GlobalTheory.InertSame
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
variable {K : Type} [Field K] [NumberField K] [StarRing K] {ST SG : Finset (HeightOneSpectrum (𝓞 E))} {S : GSD K}
namespace GlobalTheory.InertSame
theorem _root_.solution (c : DecoPts S E n ST SG) (S0 : Set (HeightOneSpectrum (𝓞 E))) : HeckeCommAll c S0 :=
  heckeCommAll_of_same c S0 fun P s t => heckeI_comm_same c P.1 P.2.1 P.2.2.1
    (fun R => P.ne_of_mem (Or.inl (Or.inr R.2))) (fun w => P.ne_of_mem (Or.inr w.2)) s t
end GlobalTheory.InertSame
