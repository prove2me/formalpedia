-- Prove2me | solution 1 for GlobalTheory.Mem.R3.RowDeco.decoAd_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:46:21.282057+00:00
-- url     : https://prove2.me/submissions/52f13742-fda3-40d1-a67c-458ba916e670

import Mathlib
import Definitions.hex_c9.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ReadsDeco
import Definitions.hex_67.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DecoRawMulLevelIwahoriReduction
import Definitions.hex_2c.hex_16.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_EventuallyCongOne
import Definitions.hex_92.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RTupQEqOneIff
import Definitions.hex_e1.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryFiniteAdelicPointAsMatrixMemFlagIwahori
import Theorems.hex_59.hex_63.Thm_GlobalTheory_Mem_R3_RowDeco_ptE_mul
import Theorems.hex_ce.hex_d9.Thm_GlobalTheory_Mem_R3_RowDeco_ptE_mem_UAd
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_bd.hex_27.Thm_Formalism_L2_Col_DecoSet_smul_val
import Theorems.hex_2d.hex_74.Thm_Formalism_L2_Col_UniLat_smul_val
import Theorems.hex_6c.hex_7d.Thm_GlobalTheory_IndefiniteRowSideFullHecke_SplitPlaceUnitaryEvaluation_SplitRepresentatives_cm
import Theorems.hex_19.hex_69.Thm_GlobalTheory_Mem_ColAd_LevGrp_decoRaw_mul_levelIwahori_reduction
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_e1.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_mul_mem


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
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.RowDeco
open GlobalTheory.Mem.R3.RowAd
variable (X : Stages) {px : PreX X.B.toPre} (I : Col2.ColIn X.B px)
namespace GlobalTheory.Mem.R3.RowDeco
theorem _root_.solution (hI : I.Ok) {U : Set I.ι} (t : TupU I U) (h q : Bridge.Gf X.toD7.sp.X')
    (hz : ptE X q ∈ Formalism.L2.Col.J0 X.toD7.sp.cm (X.B.R.N X.B.R.m - 1) ∅) :
    decoAd X I t (h * q) =
      ((1 : Formalism.L2.Col.UF X.B.fields.E (X.B.R.N X.B.R.m - 1)),
        ((Formalism.L2.Col.redG X.toD7.sp.cm (X.B.R.N X.B.R.m - 1) ∅ (Formalism.L2.Col.rowSG (X.B.primes px) I.sel t.1) ⟨ptE X q, hz⟩)⁻¹ :
          Formalism.L2.Col.GLG X.B.fields.E (X.B.R.N X.B.R.m - 1) (Formalism.L2.Col.rowSG (X.B.primes px) I.sel t.1))) •
        decoAd X I t h := by
  have hh := ptE_mem_UAd X I hI h
  have hq := ptE_mem_UAd X I hI q
  unfold decoAd Formalism.L2.Col.decoOf
  rw [ptE_mul]
  split_ifs with h1 h2 h2
  · apply Subtype.ext
    rw [Formalism.L2.Col.DecoSet.smul_val]
    exact ColAd.LevGrp.decoRaw_mul_levelIwahori_reduction X.toD7.sp.cm (ptE X h) (ptE X q) hz
  · exact absurd (Formalism.L2.Col.decorated_lattice_exists X.toD7.sp.cm _ _ _ _ hh) h2
  · exact absurd (Formalism.L2.Col.decorated_lattice_exists X.toD7.sp.cm _ _ _ _ (mul_mem hh hq)) h1
  · exact absurd (Formalism.L2.Col.decorated_lattice_exists X.toD7.sp.cm _ _ _ _ (mul_mem hh hq)) h1
end GlobalTheory.Mem.R3.RowDeco
