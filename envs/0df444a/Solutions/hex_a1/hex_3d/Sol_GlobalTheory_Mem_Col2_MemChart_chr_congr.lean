-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.MemChart.chr_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:21:02.73022+00:00
-- url     : https://prove2.me/submissions/3c06755c-20e8-4e58-ab87-b65575432d6d

import Mathlib
import Definitions.hex_d7.hex_69.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SetStab
import Definitions.hex_3d.hex_d2.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_RedPDivOfUnit
import Definitions.hex_3e.hex_59.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BaseFieldsDefiniteLaws
import Definitions.hex_cd.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnSpacesStandardInFrameCoordsStatement
import Definitions.hex_6d.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DecoratedLatticeDiagonalBasePointMulStatement
import Definitions.hex_d9.hex_23.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnitaryDiagonalBasePointLevelPrimeStatement
import Definitions.hex_85.hex_85.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CouplingCosetInFramesEqIffReductionEqStatement
import Definitions.hex_d2.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ColumnPointEqOfDecoAndCosetReductionStatement
import Definitions.hex_9d.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCouplingCosetWithGivenReductionStatement
import Definitions.hex_14.hex_df.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAdelicPointDecoratedLatticeAllTwistsStatement
import Definitions.hex_95.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsMemberStepCharts
import Theorems.hex_30.hex_23.Thm_GlobalTheory_Mem_Col2_MemChart_chr_eq
import Theorems.hex_55.hex_f6.Thm_GlobalTheory_Mem_Col2_MemChart_yStd_spec
import Theorems.hex_5a.hex_5d.Thm_GlobalTheory_Mem_Col2_MemChart_dia_of_pt
import Theorems.hex_e6.hex_b1.Thm_GlobalTheory_Mem_Col2_ColIn_twistPrimes_reference_tuple_eq_empty
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm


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
open scoped TensorProduct
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.MemChart
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
variable {B : Base} {X : PreX B.toPre} (I : TC B X)
namespace GlobalTheory.Mem.Col2.MemChart
theorem _root_.solution (hPr : (B.primes X).Ok) (hI : I.Ok) {u : B.Word} {i : ℕ} (c : (I.stp u I.mu0 i).Cl) (b : (I.stp u I.mu0 i).β) (hb : c.1 = b)
    (C : ∀ w : (B.primes X).vGs, Set (Fin (B.R.N i) → 𝓞 B.fields.E ⧸ w.1.asIdeal))
    (x : levU B.sp.cm (B.R.N i) ((B.primes X).vT u) (B.primes X).vGs (chG (lvG I i b) C)) (κ : (I.stp u I.mu0 i).G c.1)
    (h1 : (I.stp u I.mu0 i).gam c.1 κ = 1)
    (h2 : PtOf (I.yStd u i c * x.1 * kStd X u (B.R.N i)) ((I.stp u I.mu0 i).act c.1 κ ((I.stp u I.mu0 i).rep c)).1.1) :
    ((levTyp (chLam (X := B.fields) B.embLL (lvG I i b) C) x : ℂˣ) : ℂ) = B.embLL (((I.stp u I.mu0 i).chr c.1 κ : B.LLˣ) : B.LL) := by
  subst hb
  exact chr_eq (X := B.fields) B.sp.cm B.embLL I.twistPrimes_reference_tuple_eq_empty (lvG I i c.1) (lvQ I i c.1) (rpI I u i c) _ C x
    (dia_of_pt hPr u (yStd_spec I hI u i c)).1 κ h1 (dia_of_pt hPr u (yStd_spec I hI u i c)).2 (dia_of_pt hPr u h2).2
end GlobalTheory.Mem.Col2.MemChart
