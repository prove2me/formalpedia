-- Prove2me | solution 1 for GlobalTheory.T.exists_localBasis_lattice_of_inverse_adelicMatrixFamily
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T06:07:25.427123+00:00
-- url     : https://prove2.me/submissions/df0d749c-739c-4fef-8a12-c3d881dba3e0

import Mathlib
import Definitions.hex_fd.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalBasisLatticeOfInverseAdelicMatrixFami
import Mathlib
import Definitions.hex_f3.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAdelicOne
import Definitions.hex_07.hex_07.Def_Formalism_LocalToGlobal_CMDeterminantIdeals_StatementG
import Definitions.hex_be.hex_bc.Def_Formalism_PolynomialDimension_WeylDim
import Definitions.hex_79.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegreeDeterminantLineTwoHermitianLattices
import Definitions.hex_97.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalBasisLatticeOfInverseAdelicMatrixFamiStatement
import Theorems.hex_89.hex_f8.Thm_GlobalTheory_LocMatBasis_exists_locBasis_inv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.DualWeyl GlobalTheory.AllWt GlobalTheory.FlatLine GlobalTheory.DefPt MvPolynomial
open scoped Matrix
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (A : HeightOneSpectrum (𝓞 K) → Matrix (Fin n) (Fin n) K), IsAdelic A → ∀ P : HeightOneSpectrum (𝓞 K), ∃ s : 𝓞 K, s ∉ P.asIdeal ∧ GlobalTheory.PtDeg.LocBasis P (locLat A) (fun j => (s : K) • ((A P)⁻¹ *ᵥ (Pi.single j 1 : Fin n → K))) := by
  first | exact @GlobalTheory.LocMatBasis.exists_locBasis_inv | exact GlobalTheory.LocMatBasis.exists_locBasis_inv | (intros; apply GlobalTheory.LocMatBasis.exists_locBasis_inv <;> assumption)
end _root_.GlobalTheory.T
