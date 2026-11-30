-- Prove2me | solution 1 for GlobalTheory.CuspRep.LocSph.tendsto_locGL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T00:44:19.951934+00:00
-- url     : https://prove2.me/submissions/ee70f7ae-87af-4adf-b25c-01e154f55f01

import Mathlib
import Definitions.hex_03.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExpoConjOfIsCsd
import Definitions.hex_42.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFixedOfMemISup
import Theorems.hex_63.hex_ff.Thm_GlobalTheory_CuspRep_LocSph_tendsto_corner

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.L2.Host GlobalTheory.CuspRep Topology Matrix Filter
open GlobalTheory GlobalTheory.CuspRep GlobalTheory.CuspRep.LocSph
variable {E : Type} [Field E] [NumberField E] {a : ℕ}
namespace GlobalTheory.CuspRep.LocSph
theorem _root_.solution (y : ∀ v : HeightOneSpectrum (𝓞 E), GL (Fin a) (v.adicCompletionIntegers E)) :
    Tendsto (fun v => locGL E a v (GeneralLinearGroup.map (v.adicCompletionIntegers E).subtype (y v))) cofinite (𝓝 1) := by
  rw [Units.isEmbedding_embedProduct.tendsto_nhds_iff]
  exact (tendsto_corner fun v => (y v).val).prodMk_nhds
    ((MulOpposite.continuous_op.tendsto _).comp (tendsto_corner fun v => ((y v)⁻¹).val))
end GlobalTheory.CuspRep.LocSph
