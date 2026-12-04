-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.CC.WA.wac_scalar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T22:32:25.013901+00:00
-- url     : https://prove2.me/submissions/a10e5f83-f569-499a-b2e6-f6ee04b9d831

import Mathlib
import Definitions.hex_1c.hex_5e.Def_Formalism_SatakeDualWeyl_StatementC
import Definitions.hex_b3.hex_c0.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Levelv
import Definitions.hex_04.hex_38.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Levelaf
import Definitions.hex_26.hex_81.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsApprox
import Definitions.hex_1d.hex_42.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_InclusionInjective
import Definitions.hex_c5.hex_de.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ClassCountConv
import Definitions.hex_bc.hex_f7.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ClassCountGenIn
import Theorems.hex_74.hex_2a.Thm_Formalism_MainNotions_Gaps_CC_WA_wac_unit_exists
import Theorems.hex_1b.hex_10.Thm_Formalism_MainNotions_Gaps_CC_WA_wac_norm_one_infinite
import Theorems.hex_72.hex_ff.Thm_Formalism_MainNotions_Gaps_CC_WA_wac_artinian
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix TensorProduct NumberField IsDedekindDomain
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.CC Formalism.MainNotions.Gaps.CC.WA
open Formalism.UG
namespace Formalism.MainNotions.Gaps.CC.WA
theorem _root_.solution {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    {n : Type} [Fintype n] [DecidableEq n] (σ : E →ₐ[F] E) (hσσ : ∀ e, σ (σ e) = e)
    (hθ : ∃ θ, σ θ ≠ θ) (v : HeightOneSpectrum (𝓞 F))
    (G : Matrix n n (E ⊗[F] v.adicCompletion F)) :
    ∃ l : E, l * σ l = 1 ∧
      IsUnit (1 + inclE (F := F) (v.adicCompletion F) (σ l) • G).det := by
  have := wac_artinian F E v
  obtain ⟨l, hl, hu⟩ := wac_unit_exists (inclE (F := F) (v.adicCompletion F)) G _
    (wac_norm_one_infinite σ hσσ hθ)
  refine ⟨l, hl, ?_⟩
  have hl' : inclE (F := F) (v.adicCompletion F) (σ l) * inclE (F := F) (v.adicCompletion F) l = 1 := by
    rw [← map_mul, mul_comm, hl, map_one]
  have e : (1 + inclE (F := F) (v.adicCompletion F) (σ l) • G) =
      inclE (F := F) (v.adicCompletion F) (σ l) •
        (inclE (F := F) (v.adicCompletion F) l • (1 : Matrix n n (E ⊗[F] v.adicCompletion F)) + G) := by
    rw [smul_add, smul_smul, hl', one_smul]
  rw [e, Matrix.det_smul]
  exact ((IsUnit.of_mul_eq_one _ hl').pow _).mul hu
end Formalism.MainNotions.Gaps.CC.WA
