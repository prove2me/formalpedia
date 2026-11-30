-- Prove2me | solution 1 for GlobalTheory.ae_ae_subgroup_mul_of_ae
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T10:05:25.988599+00:00
-- url     : https://prove2.me/submissions/83561328-e306-416f-bd13-1c59f19ef9bf

import Mathlib
import Definitions.hex_6d.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FundamentalDomainSubgroupMeasureConst

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Pointwise
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution {G : Type} [Group G] [MeasurableSpace G] [MeasurableMul₂ G]
    (μ : Measure G) [SFinite μ] [μ.IsMulLeftInvariant] (H : Subgroup G) (ν : Measure H)
    [SFinite ν] {P : G → Prop} (hP : ∀ᵐ x ∂μ, P x) :
    ∀ᵐ g ∂μ, ∀ᵐ p : H ∂ν, P ((p : G) * g) := by
  have hΦ : MeasurePreserving (fun z : H × G => (id z.1, (z.1 : G) * z.2))
      (ν.prod μ) (ν.prod μ) := by
    refine MeasurePreserving.skew_product (g := fun (p : H) (x : G) => (p : G) * x)
      (MeasurePreserving.id ν) ?_ ?_
    · exact (measurable_subtype_coe.comp measurable_fst).mul measurable_snd
    · exact Filter.Eventually.of_forall fun p => map_mul_left_eq_self μ (p : G)
  have h1 : ∀ᵐ z ∂(ν.prod μ), P z.2 := by
    rw [ae_iff]
    have : {z : H × G | ¬ P z.2} = Set.univ ×ˢ {x | ¬ P x} := by ext z; simp
    rw [this, Measure.prod_prod, (ae_iff).1 hP, mul_zero]
  have h2 : ∀ᵐ z ∂(ν.prod μ), P ((z.1 : G) * z.2) := hΦ.quasiMeasurePreserving.ae h1
  have h3 : ∀ᵐ w ∂(μ.prod ν), P ((w.2 : G) * w.1) :=
    (Measure.measurePreserving_swap (μ := μ) (ν := ν)).quasiMeasurePreserving.ae h2
  exact Measure.ae_ae_of_ae_prod h3
end GlobalTheory
