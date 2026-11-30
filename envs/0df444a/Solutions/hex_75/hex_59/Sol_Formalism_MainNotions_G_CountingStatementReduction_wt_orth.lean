-- Prove2me | solution 1 for Formalism.MainNotions.G.CountingStatementReduction.wt_orth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T20:10:27.423135+00:00
-- url     : https://prove2.me/submissions/a9775568-9cee-447c-9562-bd096679e9d4

import Definitions.hex_4f.hex_80.Def_Formalism_SharpRestriction_GrowthBounds_FlipOneThree
import Definitions.hex_dc.hex_bf.Def_Formalism_MahlerMeasure_CoarseLevelSlackInequalities
import Definitions.hex_5e.hex_ef.Def_Formalism_PolynomialDimension_FinalM
import Definitions.hex_17.hex_73.Def_Formalism_ThetaLogCoordinates_TraceIsometryWeights_DischargeHeightBound
import Definitions.hex_74.hex_b3.Def_Formalism_ThetaLogCoordinates_PartnerMeanCoordinates_LatticeTheoremEps28Valid
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
import Definitions.hex_7c.hex_50.Def_Lemmata_GeneralBFactLeftBisForm_Imports
import Definitions.hex_35.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_CountingStatementReduction
import Theorems.hex_53.hex_d3.Thm_Formalism_MainNotions_G_GLWeightTheory_mem_weightSpace_iff_diagonal_rep


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.CountingStatementReduction
open Formalism.MainNotions.flipOneThree Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory MvPolynomial
variable {K V : Type} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
attribute [local semireducible] uS

namespace Formalism.MainNotions.G.CountingStatementReduction
theorem _root_.solution {n : ℕ} {E : GLOps n K V} (B : V →ₗ[K] V →ₗ[K] K)
    (hB : ∀ a b x y, B (E a b x) y = B x (E b a y)) {la ν : Fin n → ℤ} (hne : ν ≠ la) {x z : V}
    (hx : x ∈ weightSp E la) (hz : z ∈ weightSp E ν) : B x z = 0 := by
  obtain ⟨c, hc⟩ : ∃ c, ν c ≠ la c := by
    by_contra h
    exact hne (funext fun a => by_contra fun h' => h ⟨a, h'⟩)
  have h1 := hB c c x z
  rw [(mem_weightSpace_iff_diagonal_rep E la x).1 hx c, (mem_weightSpace_iff_diagonal_rep E ν z).1 hz c, map_smul, map_smul,
    LinearMap.smul_apply, smul_eq_mul, smul_eq_mul] at h1
  have h2 : ((la c : K) - (ν c : K)) * B x z = 0 := by rw [sub_mul, h1, sub_self]
  rcases mul_eq_zero.1 h2 with h3 | h3
  · exfalso
    apply hc
    have : (la c : K) = (ν c : K) := sub_eq_zero.1 h3
    exact_mod_cast this.symm
  · exact h3
end Formalism.MainNotions.G.CountingStatementReduction
