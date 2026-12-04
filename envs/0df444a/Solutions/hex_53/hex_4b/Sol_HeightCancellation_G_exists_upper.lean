-- Prove2me | solution 1 for HeightCancellation.G.exists_upper
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T12:03:54.245456+00:00
-- url     : https://prove2.me/submissions/52c46ec7-633d-4ed4-a29f-ca8bf90530df

import Definitions.hex_14.hex_72.Def_Development_WeilBound_CoreStatements_MultihomogeneousSquares_SingSt
import Definitions.hex_3f.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptFiniteExtension
import Definitions.hex_24.hex_05.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GramMatrixTwoFrames
import Definitions.hex_57.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_MemAbLocusIff
import Definitions.hex_06.hex_83.Def_Development_WeilBound_CoreStatements_JacobiBlockDeterminants_ExistsColFrame
import Theorems.hex_a0.hex_d5.Thm_GlobalTheory_CompanionTheory_Ar_GrNorm_exists_coeff_of_mem_flagStep
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open HeightCancellation HeightCancellation.G
open AlgebraicGeometry CategoryTheory NumberField Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB
open SquareStatements.Sing
open scoped ComplexOrder
variable {Ω : Type} [Field Ω] {V : Type} [AddCommGroup V] [Module Ω V] {r : ℕ}
namespace HeightCancellation.G
theorem _root_.solution {b b₀ : Fin r → V} (h : ∀ s, flagStep Ω b s = flagStep Ω b₀ s) :
    ∃ U : Matrix (Fin r) (Fin r) Ω, U.BlockTriangular id ∧ b = colFrame b₀ U := by
  have hm : ∀ k : Fin r, b k ∈ flagStep Ω b₀ (k + 1) := fun k =>
    h _ ▸ Submodule.subset_span ⟨k, Nat.lt_succ_self _, rfl⟩
  choose d hd hd' using fun k => GrNorm.exists_coeff_of_mem_flagStep (hm k)
  exact ⟨Matrix.of fun p q => d q p, fun p q hpq => hd q p hpq, funext hd'⟩
end HeightCancellation.G
