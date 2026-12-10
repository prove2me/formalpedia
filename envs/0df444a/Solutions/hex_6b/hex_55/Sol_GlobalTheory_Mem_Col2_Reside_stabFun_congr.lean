-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.Reside.stabFun_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-10T11:18:55.597153+00:00
-- url     : https://prove2.me/submissions/76685016-48de-4c80-9567-efad1bfabcd0

import Mathlib
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_77.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FunKilled
import Definitions.hex_11.hex_47.Def_Formalism_LocalToGlobal_Columns_RecLevelStep
import Definitions.hex_95.hex_93.Def_Formalism_LocalToGlobal_Columns_LevPackFrLat
import Definitions.hex_5c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnSpacesStandardInFrameCoords
import Definitions.hex_8b.hex_30.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InclMulInvMul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
open scoped TensorProduct
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.Reside
namespace GlobalTheory.Mem.Col2.Reside
theorem _root_.solution {m A R M M' : Type} [Fintype m] [DecidableEq m] [CommRing A] [CommRing R] [Algebra R A]
    [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M'] (Λ : Submodule R (m → A)) (f : Λ →ₗ[R] M) (f' : Λ →ₗ[R] M')
    (hk : ∀ x, f x = 0 → f' x = 0) {g : GL m A} (hg : g ∈ stabFun Λ f) : g ∈ stabFun Λ f' := by
  obtain ⟨h1, h2⟩ := hg
  refine ⟨h1, fun x => ?_⟩
  have h3 := hk (⟨(g : Matrix m m A) *ᵥ x.1, (h1 x.1).1 x.2⟩ - x) (by rw [map_sub, h2, sub_self])
  rwa [map_sub, sub_eq_zero] at h3
end GlobalTheory.Mem.Col2.Reside
