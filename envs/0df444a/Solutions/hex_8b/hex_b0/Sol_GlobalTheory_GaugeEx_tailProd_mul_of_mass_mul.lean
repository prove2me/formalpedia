-- Prove2me | solution 1 for GlobalTheory.GaugeEx.tailProd_mul_of_mass_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T01:39:16.989609+00:00
-- url     : https://prove2.me/submissions/d738369d-4f0e-479c-9b1f-e3f8c33e8c18

import Mathlib
import Definitions.hex_cb.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_T2SpaceNumberFieldInfiniteAdeles
import Definitions.hex_fb.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TailProdMulOfLatticeMassMul
import Theorems.hex_c8.hex_08.Thm_GlobalTheory_GaugeEx_summable_abs_mul_sub_one
import Theorems.hex_37.hex_d6.Thm_GlobalTheory_GaugeEx_multipliable_subtype_of_summable_abs
import Theorems.hex_02.hex_2a.Thm_GlobalTheory_GaugeEx_tprod_nonneg_of_multipliable

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.GaugeEx
open scoped TensorProduct NNReal ENNReal
open GlobalTheory GlobalTheory.GaugeEx
namespace GlobalTheory.GaugeEx
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (d : ℕ) (b : Module.Basis (Fin d) F E) (n₁ M₁ n₂ M₂ n₃ M₃ : ℕ) (mi : Measure (Fin n₁ → Fin M₁ → Ainf F ⊗[F] E)) (mv : ∀ v : HeightOneSpectrum (𝓞 F), Measure (Fin n₁ → Fin M₁ → Fv F v ⊗[F] E)) (mi' : Measure (Fin n₂ → Fin M₂ → Ainf F ⊗[F] E)) (mv' : ∀ v : HeightOneSpectrum (𝓞 F), Measure (Fin n₂ → Fin M₂ → Fv F v ⊗[F] E)) (Nv : ∀ v : HeightOneSpectrum (𝓞 F), Measure (Fin n₃ → Fin M₃ → Fv F v ⊗[F] E)) (S₀ : Finset (HeightOneSpectrum (𝓞 F))), Conv b mi mv → Conv b mi' mv' → (∀ v ∉ S₀, Nv v (latV b v) = mv v (latV b v) * mv' v (latV b v)) → (Summable fun v => |(Nv v (latV b v)).toReal - 1|) ∧ ∀ S : Finset (HeightOneSpectrum (𝓞 F)), S₀ ⊆ S → tailProd b Nv S = tailProd b mv S * tailProd b mv' S := by
  intro F E _ _ _ _ _ d b n₁ M₁ n₂ M₂ n₃ M₃ mi mv mi' mv' Nv S₀ h h' hN
  refine ⟨?_, fun S hS => ?_⟩
  · refine (summable_abs_mul_sub_one h.2.2 h'.2.2).congr_cofinite ?_
    filter_upwards [S₀.eventually_cofinite_notMem] with v hv
    rw [hN v hv, ENNReal.toReal_mul]
  · have m := multipliable_subtype_of_summable_abs h.2.2 (fun v => v ∉ S)
    have m' := multipliable_subtype_of_summable_abs h'.2.2 (fun v => v ∉ S)
    unfold tailProd
    rw [← ENNReal.ofReal_mul (tprod_nonneg_of_multipliable m fun _ => ENNReal.toReal_nonneg),
      ← m.tprod_mul m']
    congr 1
    refine tprod_congr fun v => ?_
    rw [hN v.1 (fun hv => v.2 (hS hv)), ENNReal.toReal_mul]
end GlobalTheory.GaugeEx
