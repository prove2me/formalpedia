-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.MahlerAdelic.continuous_tinv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T18:06:00.522606+00:00
-- url     : https://prove2.me/submissions/712d6c75-32eb-40ae-a5c8-4a3ea1cff0ed

import Mathlib
import Definitions.hex_e5.hex_f3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IsotropicMahlerBounds_LogAbsoluteWedges_LogAbsBasic
import Definitions.hex_03.hex_34.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MahlerBoundOfDegree
import Definitions.hex_d2.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DegreeBoundedOfBasis
import Definitions.hex_22.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DegreeRationalSubspace
import Definitions.hex_1f.hex_8d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DegreeBasisGeneral
import Definitions.hex_2b.hex_40.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdelicDegreeFormula
import Definitions.hex_72.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteSupportOfSize
import Definitions.hex_84.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SizeFinitePlaces
import Definitions.hex_33.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LogAbsBasicFacts
import Definitions.hex_7e.hex_51.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MultiplicativityFinitePlaces
import Definitions.hex_8d.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DeterminantMonotonicity
import Definitions.hex_42.hex_87.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MultiplicativityInfinitePlaces
import Definitions.hex_a2.hex_fc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WedgeBoundFinitePlaces
import Definitions.hex_e5.hex_28.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WedgeBoundInfinitePlaces
import Definitions.hex_a3.hex_83.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdelicGLNormOneSplit
import Definitions.hex_68.hex_ce.Def_GroundTheory_AutomorphicForms_ReductionMahler
import Definitions.hex_50.hex_78.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BlockMahlerBound
import Theorems.hex_d8.hex_91.Thm_GlobalTheory_CompanionTheory_MahlerAdelic_tinv_val
import Theorems.hex_a8.hex_ab.Thm_GlobalTheory_CompanionTheory_MahlerAdelic_tinv_inv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D1
open GroundTheory.Automorphic GroundTheory.Global
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MahlerAdelic
variable {A : Type} [CommRing A] {n : ℕ}
namespace GlobalTheory.CompanionTheory.MahlerAdelic
theorem _root_.solution [TopologicalSpace A] [IsTopologicalRing A] : Continuous (tinv A n) := by
  refine Units.continuous_iff.2 ⟨?_, ?_⟩
  · have : (Units.val ∘ (tinv A n)) = fun g : GL (Fin n) A =>
        ((g⁻¹ : GL (Fin n) A) : Matrix (Fin n) (Fin n) A)ᵀ := funext tinv_val
    rw [this]
    exact Units.continuous_coe_inv.matrix_transpose
  · have : (fun g : GL (Fin n) A => (((tinv A n g)⁻¹ : GL (Fin n) A) : Matrix (Fin n) (Fin n) A)) =
        fun g : GL (Fin n) A => (g : Matrix (Fin n) (Fin n) A)ᵀ := by
      funext g
      rw [tinv_inv, tinv_val, inv_inv]
    change Continuous (fun g : GL (Fin n) A => (((tinv A n g)⁻¹ : GL (Fin n) A) : Matrix (Fin n) (Fin n) A))
    rw [this]
    exact Units.continuous_val.matrix_transpose
end GlobalTheory.CompanionTheory.MahlerAdelic
