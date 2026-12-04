-- Prove2me | solution 1 for GlobalTheory.AdelicOrthFrame.exists_of_components
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T01:39:21.403319+00:00
-- url     : https://prove2.me/submissions/76acb69f-522e-4b7a-9562-1a4ae783f525

import Mathlib
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_33.hex_52.Def_Formalism_LocalToGlobal_IndefiniteReal_CutTuples2
import Definitions.hex_cc.hex_61.Def_Formalism_LocalToGlobal_Divisibility_LiftLatLemmas
import Definitions.hex_d5.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinRepApply
import Definitions.hex_b8.hex_15.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIdemOfAlgebraMap
import Definitions.hex_d7.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegralChangeBaseFrameOrthonormal
import Theorems.hex_40.hex_51.Thm_GlobalTheory_AdelicOrthFrame_tmul_mem
import Theorems.hex_7e.hex_27.Thm_GlobalTheory_AdelicOrthFrame_exists_coeff
import Theorems.hex_ad.hex_88.Thm_GlobalTheory_LatticeLocalGlobal_exists_coeff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsDedekindDomain NumberField
open scoped TensorProduct Matrix
open GlobalTheory GlobalTheory.AdelicOrthFrame
open GlobalTheory.SelfDualGenus ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
attribute [local instance] IsCMField.starRing
local notation "𝔽" => maximalRealSubfield E
local notation "𝔸" => E ⊗[maximalRealSubfield E] Formalism.L2.Herm.Af (maximalRealSubfield E)
local notation "𝕆" => Formalism.L2.Herm.intAf (maximalRealSubfield E) E
namespace GlobalTheory.AdelicOrthFrame
theorem _root_.solution (z : ∀ v : HeightOneSpectrum (𝓞 𝔽), LocAlg v) (hz : ∀ v, z v ∈ locOrder v) :
    ∃ Z : 𝕆, ∀ v, ev v Z = z v := by
  obtain ⟨k, x, hx⟩ := Module.Finite.exists_fin (R := ℤ) (M := 𝓞 E)
  choose a ha using fun v => exists_coeff x hx v (hz v)
  let A : Fin k → Formalism.L2.Herm.Af 𝔽 := fun j =>
    ⟨fun v => a v j, Filter.Eventually.of_forall fun v => (a v j).2⟩
  refine ⟨⟨∑ j, (x j : E) ⊗ₜ A j, Subring.sum_mem _ fun j _ => tmul_mem _ _ fun v => (a v j).2⟩, fun v => ?_⟩
  rw [ha v]
  exact map_sum (ev v) (fun j => (x j : E) ⊗ₜ A j) Finset.univ
end GlobalTheory.AdelicOrthFrame
