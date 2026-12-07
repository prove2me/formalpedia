-- Prove2me | solution 1 for GlobalTheory.FinFinite.finite_image_of_isLocallyConstant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T13:40:31.888899+00:00
-- url     : https://prove2.me/submissions/8f48572e-4c8b-4164-9a9b-417f79b2ec33

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_d0.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DecayNonneg
import Definitions.hex_46.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HTensEqZero
import Definitions.hex_32.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymplecticFormBlockVanishing
import Definitions.hex_90.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawTypeASchwartzTripleSecond
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_ef.hex_1f.Thm_GlobalTheory_Cont_IsExtAt_eventually


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.FinFinite
open GlobalTheory.HeisSchA
namespace GlobalTheory.FinFinite
theorem _root_.solution {P Z Y : Type} [TopologicalSpace P] [TopologicalSpace Z] [Zero Y]
    (Φ : P → Z → Y) (hΦ : IsLocallyConstant fun q : P × Z => Φ q.1 q.2) {K : Set P} (hK : IsCompact K)
    {C : Set Z} (hC : IsCompact C) (h0 : ∀ p ∈ K, ∀ z ∉ C, Φ p z = 0) : (Φ '' K).Finite := by
  haveI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hl : IsLocallyConstant fun p : K => Φ p.1 := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro p₀
    have h1 : ∀ᶠ p in 𝓝 p₀.1, ∀ z ∈ C, Φ p z = Φ p₀.1 z := by
      refine hC.eventually_forall_of_forall_eventually fun z _ => ?_
      have h2 := hΦ.eventually_eq (p₀.1, z)
      have h3 : ∀ᶠ q : P × Z in 𝓝 (p₀.1, z), Φ p₀.1 q.2 = Φ p₀.1 z :=
        (hΦ.comp_continuous (f := fun q : P × Z => (p₀.1, q.2)) (by fun_prop)).eventually_eq (p₀.1, z)
      filter_upwards [h2, h3] with q e2 e3
      rw [e2, e3]
    filter_upwards [continuous_subtype_val.continuousAt.eventually h1] with p hp
    funext z
    by_cases hz : z ∈ C
    · exact hp z hz
    · rw [h0 _ p.2 z hz, h0 _ p₀.2 z hz]
  rw [Set.image_eq_range]
  exact hl.range_finite
end GlobalTheory.FinFinite
