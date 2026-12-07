-- Prove2me | solution 1 for GlobalTheory.RamLine.GQ_le_ratNear
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-07T21:00:52.430615+00:00
-- url     : https://prove2.me/submissions/0ad0544e-23ab-4f5f-a2a1-e6d5b911b2b7

import Mathlib
import Definitions.hex_e7.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsSumFrame
import Definitions.hex_4b.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_PowClassNumberIntegral
import Definitions.hex_a3.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsOpenCongruenceIdelesAndRealFiniteParts
import Definitions.hex_9b.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsTameRamified
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_70.hex_31.Thm_GlobalTheory_MixModel_incA_injective
import Theorems.hex_3d.hex_89.Thm_GlobalTheory_MixModel_mem_GQ_iff
import Theorems.hex_a7.hex_42.Thm_GlobalTheory_MixModel_mem_ratMx
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.FinPl GlobalTheory.MixPer GlobalTheory.MixModel GlobalTheory.Unf GlobalTheory.LatPair ValuativeRel NumberField Filter
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.RamLine
variable {D : D7}
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable (p : SplitPt D k)
variable {p} {N : ℕ}
variable {S : HSp D} [Subsingleton (Fin S.rank)] (i : Fin S.rank)
namespace GlobalTheory.RamLine
theorem _root_.solution : GQ S ≤ ratNear p N i := by
  intro g hg
  obtain ⟨γ, hγ⟩ := mem_ratMx.1 ((mem_GQ_iff S g).1 hg)
  have h1 : mt S g i i = incA D (γ i i) := by rw [← hγ]; rfl
  have h2 : incA D (star (γ i i) * γ i i) = 1 := by
    rw [RingHom.map_mul, ← ent_norm i g, h1]; rfl
  refine ⟨star (γ i i), ?_, ?_⟩
  · rw [star_star, mul_comm]
    exact incA_injective (h2.trans (RingHom.map_one _).symm)
  · rw [h1, ← RingHom.map_mul, mul_comm, h2]
    exact near_one
end GlobalTheory.RamLine
