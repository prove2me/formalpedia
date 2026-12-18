-- Prove2me | solution 1 for GlobalTheory.ChainDesc.KerJ.piMap_mem_baseOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-18T01:43:57.072523+00:00
-- url     : https://prove2.me/submissions/c917be9f-8a10-4233-93ae-b78455e1acc2

import Mathlib
import Definitions.hex_75.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrdInjective
import Definitions.hex_e8.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumPullbackEqZeroIff
import Definitions.hex_05.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorRelationLatticeNonzerodivisorStatement
import Definitions.hex_c0.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VectorBundleSectionsFiniteProjectiveStatement
import Definitions.hex_e7.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackChainCoverUnique
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_f6.hex_2c.Thm_ReciprocityTheory_L2DbarEstimates_C_mv
import Theorems.hex_69.hex_48.Thm_ReciprocityTheory_L2DbarEstimates_mv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
open CategoryTheory Limits AlgebraicGeometry IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.LocM GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains GlobalTheory.BundleChernComparison
open GlobalTheory.Twist (resM)
open Formalism.MainNotions.DIV.Cons (intO)
open GlobalTheory.GroupBplus (AffOp)
open GlobalTheory.RingChain (RChain mv baseOf Qt IsFrobLin)
open GlobalTheory.ChainPts.PullHT (pullA)
open GlobalTheory.PerfdLat (piMap)
open scoped TensorProduct Pointwise
open GlobalTheory.ChainPts
open GlobalTheory.ChainDesc
set_option autoImplicit false
open GlobalTheory GlobalTheory.ChainDesc GlobalTheory.ChainDesc.KerJ
namespace GlobalTheory.ChainDesc.KerJ
theorem _root_.solution {A R : Type} [CommRing A] [CommRing R] (φ : A →+* R) {h : ℕ} {π : A} {x : Fin h → A}
    (hx : x ∈ baseOf π h) : piMap φ (Fin h) x ∈ baseOf (φ π) h := by
  obtain ⟨y, -, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 hx
  refine (Submodule.mem_smul_pointwise_iff_exists _ _ _).2 ⟨piMap φ (Fin h) y, trivial, ?_⟩
  rw [LinearMap.map_smulₛₗ]
end GlobalTheory.ChainDesc.KerJ
