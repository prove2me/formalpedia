-- Prove2me | solution 1 for GlobalTheory.ConjHalfHeis.mem_localization_of_mem_halfBO
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-11T16:56:29.636218+00:00
-- url     : https://prove2.me/submissions/3c6e273b-18ba-46d1-867f-3531bd1eb257

import Mathlib
import Definitions.hex_dd.hex_88.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SplitPart
import Definitions.hex_96.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_GaussianReadingFiniteRationalHeisenbergTranslate
import Definitions.hex_08.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_OmAtSmulRight
import Definitions.hex_5a.hex_49.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_EventuallyFinEqOne
import Definitions.hex_40.hex_28.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_DifferentiableOfChar
import Definitions.hex_af.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SelfDualLatticePairingDual
import Definitions.hex_2e.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaSupportInDivLattice
import Definitions.hex_d7.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdempotentMulEqZeroOfOrthogonal
import Definitions.hex_8c.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergOperatorFinitePartLatticeVacuumSign
import Definitions.hex_66.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeIsometrySignFirst
import Definitions.hex_d7.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdempotentMulEqZeroOfOrthogonal
import Definitions.hex_48.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SmulMemLatO
import Definitions.hex_be.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FinRatMemLatOOfPerO
import Definitions.hex_9c.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CmulMemPerOOfMemHalfBO
import Definitions.hex_ac.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsPrimeToDvdAway
import Definitions.hex_d7.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FinPartIdemSumMulInvMem
import Definitions.hex_85.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_OffIdempotentMemIdealTwoIntegers
import Definitions.hex_3a.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SymplOHEqZeroOfHO
import Definitions.hex_5d.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CharSymplOHConjHalfRest
import Definitions.hex_4c.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AlVEmbHEqNegOneZpow
import Definitions.hex_09.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SelfDualCOf
import Definitions.hex_6d.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsDenominatorAvoidingGivenPrimes
import Definitions.hex_27.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeisenbergOperatorConjugateHalfVacuumEqSemichara
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_7c.hex_f1.Thm_Formalism_L2_Ker_mem_twO
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.Forms Formalism.L2.Ker Formalism.UG
open NumberField IsDedekindDomain Matrix MeasureTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.MixPer GlobalTheory.Core.Rk GlobalTheory.AdForm
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.ConjHalfHeis
namespace GlobalTheory.ConjHalfHeis
theorem _root_.solution {E : Type} [Field E] [NumberField E] [StarRing E] {a b : ℕ}
    (SS : Finset (HeightOneSpectrum (𝓞 E))) (M : Submodule (𝓞 E) (Formalism.L2.Col.HomE E a b)) (c : ℕ)
    (y : Formalism.L2.Col.HomE E a b) (hy : y ∈ halfBO SS M c) (Q : HeightOneSpectrum (𝓞 E))
    (hQ : ¬ (Q ∈ SS ∨ Formalism.L2.Col.conjPrime₂ Q ∈ SS)) : y ∈ Formalism.HermitianLatticesTheory.localization₂ Q.asIdeal M := by
  have h1 := (Formalism.L2.Ker.mem_twO M c _ y).1 hy Q
  have h0 : expS SS Q = 0 := by
    unfold expS
    rw [if_neg (fun h => hQ (Or.inl h)), if_neg (fun h => hQ (Or.inr h))]
  rw [h0, zpow_zero, inv_one, one_smul] at h1
  exact h1
end GlobalTheory.ConjHalfHeis
