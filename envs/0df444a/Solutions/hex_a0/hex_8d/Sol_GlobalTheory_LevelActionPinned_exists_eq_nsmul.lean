-- Prove2me | solution 1 for GlobalTheory.LevelActionPinned.exists_eq_nsmul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T20:44:39.803395+00:00
-- url     : https://prove2.me/submissions/37a0bdde-66d0-4fe0-ae6d-f6abb3980d3d

import Mathlib
import Definitions.hex_5b.hex_c9.Def_Formalism_LocalToGlobal_IndefiniteReal_OneMapT
import Definitions.hex_b2.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ActLevOfLiftsOfEqOne
import Definitions.hex_48.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MemLatOIffExistsActO
import Definitions.hex_9c.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FrameUniformEmbeddingSecond
import Definitions.hex_5d.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MulVecMemOfFrame
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_58.hex_ee.Thm_GlobalTheory_MarkCoset_latG_spec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
noncomputable section
open GlobalTheory GlobalTheory.LevelActionPinned
open NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj
  Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.FWT
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Datum Level Moduli Coeff)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace GlobalTheory.LevelActionPinned
theorem _root_.solution {V : HSp D} {La : Type} [AddCommGroup La] [Module (𝓞 D.host.E) La]
    {ι : La →ₗ[𝓞 D.host.E] (Fin V.rank → D.host.E)} (hι : LatEmb V ι) {M : ℕ} (hM : M ≠ 0) (x : La) :
    ∀ w ∈ latGHat V 1, fvec V ι x = M • w → ∃ x', x = M • x' := by
  intro w hw e
  have hM' : (M : D.host.E) ≠ 0 := Nat.cast_ne_zero.2 hM
  have h1 : finVec V ((M : D.host.E)⁻¹ • ι x) = w := by
    funext i
    have e₁ : (1 : Af D.host.F) ⊗ₜ[D.host.F] (ι x i) = M • w i := congrFun e i
    let j : D.host.E →ₐ[D.host.F] Af D.host.F ⊗[D.host.F] D.host.E := Algebra.TensorProduct.includeRight
    have e₂ : j (ι x i) = j M * w i := by rw [map_natCast, ← nsmul_eq_mul]; exact e₁
    show j ((M : D.host.E)⁻¹ * ι x i) = w i
    rw [map_mul, e₂, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hM', map_one, one_mul]
  obtain ⟨x', hx'⟩ : (M : D.host.E)⁻¹ • ι x ∈ LinearMap.range ι := by
    rw [hι.2, (GlobalTheory.MarkCoset.latG_spec D V 1).1, h1]; exact hw
  refine ⟨x', hι.1 ?_⟩
  rw [map_nsmul, hx', ← Nat.cast_smul_eq_nsmul D.host.E, smul_smul, mul_inv_cancel₀ hM', one_smul]
end GlobalTheory.LevelActionPinned
