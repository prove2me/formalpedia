-- Prove2me | solution 1 for GlobalTheory.Core.Rk.OrthIsom.exists_of_swap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T17:14:11.238842+00:00
-- url     : https://prove2.me/submissions/8a5ffd15-3fc7-494e-99f8-57bffd52f026

import Mathlib
import Definitions.hex_1b.hex_df.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IntegrandSZero
import Definitions.hex_c1.hex_56.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemHatIffOfSelfDual
import Definitions.hex_37.hex_69.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinCongMemLevEnv
import Definitions.hex_62.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsUnitaryFiniteAdelicMapSelfDualCompletions
import Theorems.hex_95.hex_81.Thm_GlobalTheory_Core_Rk_OrthIsom_swap_symm_mem_HR
import Theorems.hex_0e.hex_35.Thm_GlobalTheory_Core_Rk_OrthIsom_swap_mulVec
import Theorems.hex_12.hex_5b.Thm_GlobalTheory_Core_Rk_OrthIsom_mem_latHat_iff_swap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ComplexConjugate Matrix NNReal
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.Cusp GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalVolumeLift (FinPl RealMat Lat IsFockVec IsSphOff HidaSetting volQ)
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalZero (ip delta swSec sZero IsKFinVec ThetaClause SectionClause CoefClause)
open GlobalTheory.Mem.Th (CptF)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Core.Rk.IP
noncomputable section
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.Rk GlobalTheory.Core.Rk.OrthIsom
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}
namespace GlobalTheory.Core.Rk.OrthIsom
theorem _root_.solution (σ : E →ₐ[F] E) (J : Matrix (Fin n) (Fin n) E) (Λ Λ' : Submodule (𝓞 E) (Fin n → E))
    (g : GL (Fin n) (E ⊗[F] Af F)) (hg : g ∈ Formalism.UG.UPts σ J (Af F))
    (h : ∀ y, y ∈ Formalism.L2.Herm.hatL (F := F) Λ ↔ g.val *ᵥ y ∈ Formalism.L2.Herm.hatL (F := F) Λ') :
    ∃ b ∈ HR (Af F) σ J, ∀ w : Fin n → Af F ⊗[F] E,
      w ∈ Formalism.MainNotions.StandardLattice.latHat F E (Λ : Set (Fin n → E)) ↔ b.val *ᵥ w ∈ Formalism.MainNotions.StandardLattice.latHat F E (Λ' : Set (Fin n → E)) := by
  refine ⟨_, swap_symm_mem_HR (Af F) σ J g hg, fun w => ?_⟩
  rw [mem_latHat_iff_swap, mem_latHat_iff_swap, swap_mulVec]
  exact h _
end GlobalTheory.Core.Rk.OrthIsom
