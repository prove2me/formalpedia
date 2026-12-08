-- Prove2me | solution 3 for GlobalTheory.CompanionTheory.LTPer.Tilt.oc_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:32:50.274312+00:00
-- url     : https://prove2.me/submissions/c1c37f3e-0363-4003-9777-d74ee0d86a03

import Mathlib
import Definitions.hex_ce.hex_30.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EvalMod
import Definitions.hex_cd.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ValuationLtOneOfEq
import Definitions.hex_46.hex_55.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalEmbeddingRangeEqField
import Definitions.hex_c8.hex_72.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsUniformizerGaloisAction
import Definitions.hex_92.hex_77.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormSubLeOfNear
import Definitions.hex_c8.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UniformizerPropertiesResidue
import Definitions.hex_a1.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UniformizerResidueFieldFinitePowerStatement
import Definitions.hex_bc.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LubinTateSequenceNormBoundsStatement
import Definitions.hex_09.hex_b9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TeichmullerCompatibleSequenceApproximationStatement
import Definitions.hex_51.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TeichmullerFixedPointApproximationStatement
import Definitions.hex_aa.hex_42.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UniformizerDividesFrobeniusDifferenceStatement
import Definitions.hex_8d.hex_36.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TeichmullerCharacterEqResidueLiftStatement
import Definitions.hex_54.hex_89.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TeichmullerResidueCongruenceStatement
import Definitions.hex_3e.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteFieldEmbeddingsDifferFrobeniusStatement
import Definitions.hex_67.hex_58.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsGaloisExtensionOfEmbeddingStatement
import Definitions.hex_d4.hex_69.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LubinTateTeichmullerSequenceCompatibilityStatement
import Definitions.hex_8e.hex_88.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FrobPowRead
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations
open GlobalTheory.HeckeGal GlobalTheory.Pst GlobalTheory.TripleGal GlobalTheory.CompanionTheory.LTHodge GlobalTheory.CompanionTheory.LTPer
open scoped Classical
open GlobalTheory.CompanionTheory.LTPer.Tilt
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LTPer GlobalTheory.CompanionTheory.LTPer.Tilt
theorem solution {l : ℕ} [Fact l.Prime] (K : FinExt l) (c : ↥(OL K)) : oc K c = omC (((c : ↥K.1) : Om l)) := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
