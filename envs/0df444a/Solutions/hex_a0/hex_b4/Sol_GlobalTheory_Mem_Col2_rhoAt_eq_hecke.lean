-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.rhoAt_eq_hecke
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T06:07:21.931484+00:00
-- url     : https://prove2.me/submissions/0976c3ba-4a30-4873-af8b-c3cd2a10d577

import Mathlib
import Definitions.hex_23.hex_b7.Def_Formalism_LocalToGlobal_HermitianColumns_InLocalDiscriminantKernel
import Definitions.hex_eb.hex_56.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BaseDataEmbeddingConj
import Definitions.hex_52.hex_59.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsRationalUnitaryDeterminantMapRationalUnitary
import Definitions.hex_bf.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TrueColumnChoicesHeckeCharReferenceEqOne
import Definitions.hex_8f.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_RedPEqZeroOfDiv
import Definitions.hex_4b.hex_de.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_StandardRankOneLatticeOfLocal
import Definitions.hex_7d.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HostCmData
import Definitions.hex_2a.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdeleCharacterTrivialOnLocalUnits
import Definitions.hex_cd.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HostCmEmbeddingProperties
import Definitions.hex_de.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryDeterminantKernelOpenAndFactor
import Definitions.hex_68.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_H90RangeEqNormOneOfIsQuad
import Definitions.hex_15.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OrdFNonnegOfIsInteger
import Definitions.hex_16.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ProdAbsNormDivsDvd
import Definitions.hex_bb.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ReferenceCharactersFactorTame
import Theorems.hex_85.hex_21.Thm_GlobalTheory_Mem_Col2_reference_characters_factor_tame
import Theorems.hex_8a.hex_ea.Thm_GlobalTheory_Mem_Col2_chiPsi_factors
import Theorems.hex_7e.hex_0b.Thm_GlobalTheory_Mem_Col2_xiDet_eq
import Theorems.hex_ae.hex_78.Thm_GlobalTheory_Mem_Col2_muTilQ_succ


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker GlobalTheory.Mem.Chr
open ReciprocityTheory.Neutral.Bridge.HCFR Neutral.B1
open Formalism.L2.Host (HChar atFin unif ordF OverP)
open Formalism.HermitianLatticesTheory (localization₂ gmap)
open GlobalTheory.CharValCompare (IsFr)
open GlobalTheory.TopStep (IsLiftFr)
open scoped TensorProduct
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {R : Ranks} (H : Formalism.BasicNotions.Host R) (SQ : Finset (HeightOneSpectrum (𝓞 H.E))) {n : ℕ}
  {ST SG Q : Finset (HeightOneSpectrum (𝓞 H.E))}
variable {H} {e : Fin R.m → R.Psi → ℚ} (C : HFrame H e)
namespace GlobalTheory.Mem.Col2
theorem _root_.solution {ξ : HChar H.E} (h : KDq H SQ ≤ (ξ.1.comp (finPartI H.E)).ker) (j : Fin R.m) (p : DecoF H.E n ST SG Q) :
    rhoAt SQ C ξ j.1 p = ((C.mu0 j * ξ).1 (ptIdl H SQ p))⁻¹ * C.chiPsi.1 (ptIdl H SQ p) ^ (-((R.N (j.1 + 1) / 2 : ℕ) : ℤ)) := by
  rw [rhoAt, muTilQ_succ, xiDet_eq SQ h, ← xiDet_eq SQ (chiPsi_factors SQ C), ← mul_inv, ← xiDet,
    xiDet_eq SQ (reference_characters_factor_tame SQ C j)]
  rfl
end GlobalTheory.Mem.Col2
