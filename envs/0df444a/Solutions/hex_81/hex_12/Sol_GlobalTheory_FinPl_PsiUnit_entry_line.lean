-- Prove2me | solution 1 for GlobalTheory.FinPl.PsiUnit.entry_line
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-08T00:06:26.457948+00:00
-- url     : https://prove2.me/submissions/1a436bcd-a53b-423b-b87b-dcc40b3ecaa6

import Mathlib
import Definitions.hex_3e.hex_d2.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ValueDoubleExact
import Definitions.hex_d7.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AdelicPointComponentsAtPlacesLatticesVacua
import Definitions.hex_03.hex_57.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_FstACoordOfInfPart
import Definitions.hex_74.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PsiUnipotentTrivialOnLevel
import Theorems.hex_d6.hex_b4.Thm_GlobalTheory_FinPl_PsiUnit_latV_mono
import Theorems.hex_06.hex_39.Thm_GlobalTheory_FinPl_PsiUnit_mulVec_colMul
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_62.hex_e1.Thm_GlobalTheory_FinPlLoc_idem_mem_intAt
import Theorems.hex_2f.hex_6b.Thm_GlobalTheory_FinPlLoc_latV_idAt
import Theorems.hex_c6.hex_55.Thm_GlobalTheory_FinPlLoc_smul_latV
import Theorems.hex_82.hex_00.Thm_GlobalTheory_MixModel_HypDec_levi_jX


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.FinPl GlobalTheory.FinPlLoc Filter Topology
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FinPl GlobalTheory.FinPl.PsiUnit
variable {D : D7}
namespace GlobalTheory.FinPl.PsiUnit
theorem _root_.solution {V V₀ : HSp D} {ρ : ℕ} (dV : HypDec V V₀ ρ) {LV : Lat V} {LV₀ : Lat V₀} {P : Pl D → Prop} {v : Pl D}
    (hv : P v) (hm : MonoAt dV LV LV₀ v) {t : GL (Fin ρ) (AE D)} (ht : InK V LV P (dV.levi t)) (i j : Fin ρ) (a : AE D)
    (ha : colMul dV.jX j a ∈ latV V LV (· = v)) : colMul dV.jX i (idem D (· = v) * t.1 i j * a) ∈ latV V LV (· = v) := by
  have h1 := latV_mono hv ha
  have h2 := smul_latV v (idem_mem_intAt (· = v)) ((ht.2 _ (latV_idAt h1)).1 h1)
  have h3 := ((hm _).1 h2).1 i
  rw [Matrix.mulVec_smul, mulVec_colMul, mulVec_colMul, dV.levi_jX, ← Matrix.mul_assoc, dV.pX_jX, Matrix.one_mul] at h3
  convert h3 using 2
  rw [Pi.smul_apply, smul_eq_mul, colMul]
  ring
end GlobalTheory.FinPl.PsiUnit
