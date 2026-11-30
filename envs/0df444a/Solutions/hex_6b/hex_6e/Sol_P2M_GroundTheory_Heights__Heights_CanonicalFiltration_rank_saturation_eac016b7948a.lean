-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_CanonicalFiltration_rank_saturation_eac016b7948a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T09:33:23.88213+00:00
-- url     : https://prove2.me/submissions/66661c8a-d264-4475-b911-35e67fe2a25f

import Mathlib
import Definitions.hex_15.hex_e5.Def_GroundTheory_HeightsAndTheta_Heights_Slopes
import Definitions.hex_f0.hex_14.Def_GroundTheory_HeightsAndTheta_Heights_Slopes_StatementsSupInf
import Definitions.hex_fd.hex_d3.Def_GroundTheory_HeightsAndTheta_Heights_Slopes_PCanonicalFiltration
import Theorems.hex_2f.hex_4d.Thm_P2M_GroundTheory_Heights__Heights_CanonicalFiltration_le_saturation_8727539b3f7d
import Theorems.hex_8e.hex_bc.Thm_P2M_GroundTheory_Heights__Heights_HermitianExtension_finrank_eq_7a942c89c61a


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open NumberField
noncomputable section
open GroundTheory.Heights₂.Heights.CanonicalFiltration
variable {K : Type} [Field K] [NumberField K] (E : HermitianBundle.{0} K)
namespace GroundTheory.Heights₂.Heights.CanonicalFiltration
theorem _root_.solution (G : Submodule (𝓞 K) E.carrier) : E.rank (saturation E G) = E.rank G := by
  set S := saturation E G
  set N : Submodule (𝓞 K) S := G.comap S.subtype
  have hN : Module.finrank (𝓞 K) N = E.rank G :=
    (Submodule.comapSubtypeEquivOfLe (le_saturation E G)).finrank_eq
  have hq := Submodule.finrank_quotient_add_finrank N
  have htor : Module.IsTorsion (𝓞 K) (S ⧸ N) := by
    intro q
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective N q
    obtain ⟨a, ha, hay⟩ := y.2
    refine ⟨⟨a, mem_nonZeroDivisors_of_ne_zero ha⟩, ?_⟩
    rw [Submonoid.smul_def, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    exact hay
  have h0 := Module.finrank_eq_zero_iff_isTorsion.mpr htor
  have hS : Module.finrank (𝓞 K) S = E.rank S := rfl
  omega
end GroundTheory.Heights₂.Heights.CanonicalFiltration
