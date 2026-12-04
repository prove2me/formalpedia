-- Prove2me | solution 1 for GlobalTheory.NL.CompD.om_mul_mem_Fil
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T10:27:28.846495+00:00
-- url     : https://prove2.me/submissions/6ce3c338-ec37-4ce3-a5d5-d8a65c5f3b74

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_ab.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankDcrisLetterDeRhamComponentEqDim
import Definitions.hex_e9.hex_33.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnramifiedSubfieldLeCyclotomicExt
import Definitions.hex_43.hex_15.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsDeRhamOfIsCrystallineSpan
import Definitions.hex_76.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeRhamDieudonneSpansTensorDeRhamPeriods
import Definitions.hex_00.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeRhamComponentWachLetterBasisFiltration
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL Module
noncomputable section
open GlobalTheory GlobalTheory.NL GlobalTheory.NL.CompD
variable {l : ℕ} [Fact l.Prime] (P : LocPrime l)
namespace GlobalTheory.NL.CompD
theorem _root_.solution (K : FinExt l) (a : ℤ) (c : Om l) (b : P.R.BdR) (hb : b ∈ (P.PD K).Fil a) :
    algebraMap (Om l) P.R.BdR c * b ∈ (P.PD K).Fil a := by
  obtain ⟨K', hK'⟩ : ∃ K' : FinExt l, c ∈ K'.1 := ⟨⟨IntermediateField.adjoin ℚ_[l] {c},
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral c)⟩,
    IntermediateField.mem_adjoin_simple_self _ c⟩
  have h1 : b ∈ (P.PD K').Fil a := by
    rw [← SetLike.mem_coe, P.PD_Fil K' K]; exact hb
  have h2 := ((P.PD K').Fil a).smul_mem ⟨c, hK'⟩ h1
  rw [← SetLike.mem_coe, P.PD_Fil K' K, Algebra.smul_def] at h2
  exact h2
end GlobalTheory.NL.CompD
