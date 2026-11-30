-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LvChain.BdProdL.lK_creL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-30T16:44:27.641755+00:00
-- url     : https://prove2.me/submissions/e973c18c-fa55-4f9f-9de6-6bf5ddf45c24

import Mathlib
import Definitions.hex_b9.hex_7e.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_InjectiveDecompositionAction
import Definitions.hex_cc.hex_c2.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_FarRegularity_LKTExists
import Definitions.hex_1a.hex_f8.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_EigenspaceCyclicDensity_CreationOperators_DifferentialBoundedSupport
import Definitions.hex_92.hex_12.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwLMulSelf
import Definitions.hex_fb.hex_a3.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_BoundaryCreationAnticommutator
import Definitions.hex_16.hex_4d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BoundaryProdCreationLeviChains
import Theorems.hex_63.hex_7d.Thm_GlobalTheory_CompanionTheory_LvChain_BdProdL_adS_creL
import Theorems.hex_45.hex_69.Thm_GlobalTheory_CompanionTheory_LvChain_liftL_creL


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD GlobalTheory.CompanionTheory.LvChain
open CompanionTheory.D.LK (Pos)
open scoped InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LvChain GlobalTheory.CompanionTheory.LvChain.BdProdL
variable {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
namespace GlobalTheory.CompanionTheory.LvChain.BdProdL
theorem _root_.solution (lev : Fin n → ℕ) (E1 E2 : Fin n → Fin n → Module.End ℂ V) (p q : Fin n) (g : Pos n) :
    (lK lev E1 E2 p q * creL (false, g) : Module.End ℂ (Cq n V)) =
      creL (false, g) * lK lev E1 E2 p q + ∑ k : Lt n, adCL false p q (false, g) k • creL k := by
  have h := adS_creL (V := V) (inRR lev) false p q (false, g)
  rw [if_pos (Or.inl rfl)] at h
  rw [← h, lK, add_mul, mul_add, liftL_creL]
  abel
end GlobalTheory.CompanionTheory.LvChain.BdProdL
