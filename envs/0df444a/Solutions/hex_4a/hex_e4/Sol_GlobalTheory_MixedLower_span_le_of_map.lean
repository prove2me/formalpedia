-- Prove2me | solution 1 for GlobalTheory.MixedLower.span_le_of_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T06:34:52.081255+00:00
-- url     : https://prove2.me/submissions/a4ba0486-a50c-4aa0-86be-3f4e6481a96a

import Mathlib
import Definitions.hex_dd.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartMem
import Definitions.hex_ab.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolarizationTransferModels
import Definitions.hex_24.hex_18.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PullbackModelArcPhiDivisor
import Definitions.hex_4a.hex_21.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsDvrExtensionClosedPointStatement
import Definitions.hex_6a.hex_15.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DvrPointBoundaryCompatibleStatement
import Definitions.hex_dc.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BlowupDivisorLineBundleTrivial
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_a5.hex_de.Thm_Formalism_MainNotions_UnusedSlot33_HK_span_le
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R Formalism.L2.Pj
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.TorRef
noncomputable section
open GlobalTheory GlobalTheory.MixedLower
namespace GlobalTheory.MixedLower
theorem _root_.solution {W V : Type} [CommRing W] [IsDomain W] [IsLocalRing W] [CommRing V] [IsDomain V] [IsLocalRing V]
    (hW : CDvr W) (f : W →+* V) (hf : Function.Injective f) [IsLocalHom f] (I : Ideal W) (a : W)
    (h : f a ∈ I.map f) : Ideal.span {a} ≤ I := by
  haveI : IsDiscreteValuationRing W := hW.1
  letI := f.toAlgebra
  have : FaithfulSMul W V := (faithfulSMul_iff_algebraMap_injective _ _).2 hf
  have : IsLocalHom (algebraMap W V) := ‹IsLocalHom f›
  have : Module.Flat W V := inferInstance
  have : Module.FaithfullyFlat W V := Module.FaithfullyFlat.of_flat_of_isLocalHom
  rw [Ideal.span_le, Set.singleton_subset_iff, ← Ideal.comap_map_eq_self_of_faithfullyFlat (B := V) I]
  exact h
end GlobalTheory.MixedLower
