-- Prove2me | solution 1 for PositivityTheory.EqVol.diagGL_mem_u
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:35:35.818226+00:00
-- url     : https://prove2.me/submissions/e6ffc59e-90e7-4bc1-913b-9dbf1ac6518c

import Definitions.hex_47.hex_e1.Def_GroundTheory_GlobalFields_Adele_Topology
import Definitions.hex_0a.hex_ec.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_StrongApproximation_SAOpenStatement
import Definitions.hex_00.hex_01.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_RelIndexNeZeroOfIsCompactOfRelOpen
import Definitions.hex_36.hex_09.Def_Development_WeilBound_CoreStatements_EqualVolumeCompactOpens_Master
import Definitions.hex_5e.hex_a1.Def_Development_WeilBound_CoreStatements_EqualVolumeCompactOpens_InclAdInjective
import Theorems.hex_e3.hex_f4.Thm_PositivityTheory_EqVol_inclAd_injective
import Theorems.hex_89.hex_11.Thm_PositivityTheory_EqVol_diagGL_val

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.EqVol
open Matrix NumberField IsDedekindDomain GlobalTheory.CompanionTheory.Ar.Cmp
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {N : ℕ}
namespace PositivityTheory.EqVol
theorem _root_.solution (c : E ≃ₐ[F] E) (J : Matrix (Fin N) (Fin N) E) (γ : GL (Fin N) E) :
    diagGL F γ ∈ UA c J ↔ γ ∈ uGrp c.toRingHom J := by
  show (diagGL F γ : Matrix (Fin N) (Fin N) (Adf F E))ᵀ * _ * _ = _ ↔ _ * _ * _ = _
  have e : ((γ : Matrix (Fin N) (Fin N) E).map (inclAd F E)).map (sigAd c) =
      ((γ : Matrix (Fin N) (Fin N) E).map c.toRingHom).map (inclAd F E) := rfl
  rw [diagGL_val, e, ← Matrix.transpose_map, ← Matrix.map_mul, ← Matrix.map_mul]
  exact (Matrix.map_injective inclAd_injective).eq_iff
end PositivityTheory.EqVol
