-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.F.Eig.GluingInclusion.wexp_rev
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T13:13:38.810672+00:00
-- url     : https://prove2.me/submissions/5d72c9d7-8f35-47d9-84ca-cae8b5227853

import Definitions.hex_19.hex_f3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_EigInert
import Definitions.hex_6f.hex_7e.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_StrictDominance_JointGeneralisedEigenvectors_JacquetLemma
import Definitions.hex_e5.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryLevelSubgroupProperties
import Definitions.hex_29.hex_03.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwahoriAndMaximalCompactCriteria
import Definitions.hex_ff.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryIwahoriFacts
import Definitions.hex_0f.hex_72.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwahoriGlValuedDatum
import Definitions.hex_c5.hex_04.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsStrictDom
import Definitions.hex_2c.hex_45.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeckeCharacterExistsUniqueStatement
import Definitions.hex_0b.hex_ae.Def_GroundTheory_GlobalFields_LocalAtPlace
import Definitions.hex_14.hex_26.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_InertEigenvalues_AdmissibleTransport
import Theorems.hex_20.hex_41.Thm_GlobalTheory_InertThetaCompare_Good_rev
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC GlobalTheory.BCT
open scoped Classical
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.Eig PositivityTheory.Rg.BcB.F.Eig.GluingInclusion
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace PositivityTheory.Rg.BcB.F.Eig.GluingInclusion
theorem _root_.solution (n : ℕ) (l : Fin (n / 2) → ℤ) (i : Fin n) : wexp n l i.rev = - wexp n l i := by
  unfold wexp
  have hr : (i.rev : ℕ) = n - 1 - i := by rw [Fin.val_rev]; omega
  have hi := i.2
  by_cases h1 : (i : ℕ) < n / 2
  · have h2 : ¬ (i.rev : ℕ) < n / 2 := by omega
    have h3 : n - 1 - (i.rev : ℕ) < n / 2 := by omega
    have e : (⟨n - 1 - (i.rev : ℕ), h3⟩ : Fin (n / 2)) = ⟨i, h1⟩ := Fin.ext (by show n - 1 - (i.rev : ℕ) = i; omega)
    rw [dif_neg h2, dif_pos h3, dif_pos h1, e]
  · by_cases h4 : n - 1 - (i : ℕ) < n / 2
    · have h5 : (i.rev : ℕ) < n / 2 := by omega
      have e : (⟨(i.rev : ℕ), h5⟩ : Fin (n / 2)) = ⟨n - 1 - i, h4⟩ := Fin.ext (by show (i.rev : ℕ) = n - 1 - i; omega)
      rw [dif_pos h5, dif_neg h1, dif_pos h4, neg_neg, e]
    · have h5 : ¬ (i.rev : ℕ) < n / 2 := by omega
      have h6 : ¬ n - 1 - (i.rev : ℕ) < n / 2 := by omega
      rw [dif_neg h5, dif_neg h6, dif_neg h1, dif_neg h4, neg_zero]
end PositivityTheory.Rg.BcB.F.Eig.GluingInclusion
