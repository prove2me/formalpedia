-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LTNorm.mem_maximalAbelian
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T23:23:35.997352+00:00
-- url     : https://prove2.me/submissions/1dc84fa4-7722-4707-819e-3f4378c9ed65

import Mathlib
import Definitions.hex_ce.hex_30.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EvalMod
import Definitions.hex_cd.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ValuationLtOneOfEq
import Definitions.hex_be.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LubinTateUnramifiedDegreeOne
import Definitions.hex_c8.hex_72.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsUniformizerGaloisAction
import Definitions.hex_52.hex_65.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalBridgeLubinTateField
import Definitions.hex_d8.hex_f3.Def_GroundTheory_LocalFields_LocalArtinBaseChange
import Definitions.hex_8d.hex_5a.Def_GroundTheory_LocalFields_ExplicitQp
import Definitions.hex_01.hex_28.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LubinTateNormCyclotomic
import Theorems.hex_fb.hex_28.Thm_GroundTheory_LocalField_Padic_maximalAbelianExtension_eq_adjoin_rootsOfUnity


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
open ValuativeRel GroundTheory.LocalField GroundTheory.LocalField.FormalGroup
open scoped GroundTheory.PAdicHodge.CyclNorms
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LTNorm
variable {l : ℕ} [Fact l.Prime]
attribute [-instance] GroundTheory.PAdicHodge.subfield_valuativeRel GroundTheory.PAdicHodge.subfield_compatible GroundTheory.PAdicHodge.subfield_isValuativeTopology GroundTheory.PAdicHodge.subfield_isNontrivial GroundTheory.PAdicHodge.isNonarchimedeanLocalField_intermediateField GroundTheory.PAdicHodge.isNonarchimedeanLocalField_tower GroundTheory.PAdicHodge.valuativeExtension_padic GroundTheory.PAdicHodge.valuativeExtension_intermediateField GroundTheory.PAdicHodge.subfield_isUltrametricDist
namespace GlobalTheory.CompanionTheory.LTNorm
theorem _root_.solution {n : ℕ} {ζ : Om l} (hζ : ζ ^ l ^ n = 1) :
    ζ ∈ maximalAbelianExtension ℚ_[l] (Om l) := by
  rw [GroundTheory.LocalField.Padic.maximalAbelianExtension_eq_adjoin_rootsOfUnity l (Om l)]
  exact IntermediateField.subset_adjoin _ _ ⟨l ^ n, pow_pos (Fact.out : l.Prime).pos n, hζ⟩
end GlobalTheory.CompanionTheory.LTNorm
