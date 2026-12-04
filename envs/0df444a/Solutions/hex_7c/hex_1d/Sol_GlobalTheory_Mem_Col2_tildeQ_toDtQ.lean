-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.tildeQ_toDtQ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T23:33:18.481944+00:00
-- url     : https://prove2.me/submissions/3b964a77-ee5d-4b7a-b99f-7ae52aa5c05c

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
import Theorems.hex_33.hex_84.Thm_GlobalTheory_Mem_Col2_toDtQ_mk
import Theorems.hex_53.hex_71.Thm_GlobalTheory_Mem_Col2_KDq_anti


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
theorem _root_.solution {SQ : Finset (HeightOneSpectrum (𝓞 H.E))} (h : Q ⊆ SQ) {χ : HChar H.E}
    (hχ : KDq H Q ≤ (χ.1.comp (finPartI H.E)).ker) (x : DtQ H SQ) : tildeQ H Q χ (toDtQ H h x) = tildeQ H SQ χ x := by
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
  rw [toDtQ_mk, tildeQ_mk H Q hχ, tildeQ_mk H SQ ((KDq_anti H h).trans hχ)]
end GlobalTheory.Mem.Col2
