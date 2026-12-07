-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.MajIwaK.norm_W_borel_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:12:34.325238+00:00
-- url     : https://prove2.me/submissions/3d4c1972-f23f-488d-af4e-2d3485c9cf35

import Mathlib
import Definitions.hex_e2.hex_68.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteAdelicGaussians_UpperRightUnipotentInvariance
import Definitions.hex_ba.hex_80.Def_GroundTheory_AutomorphicForms_ReductionFinite
import Definitions.hex_68.hex_ce.Def_GroundTheory_AutomorphicForms_ReductionMahler
import Definitions.hex_ce.hex_34.Def_GroundTheory_GlobalFields_TateThesis_AdelePoissonUniform
import Definitions.hex_3b.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormWBorelMul
import Theorems.hex_e1.hex_8e.Thm_GlobalTheory_CompanionTheory_MajIwaK_eq_uni_mul_dg
import Theorems.hex_6c.hex_46.Thm_GlobalTheory_CompanionTheory_MajIwaK_dg_eq_scalar_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm Ad3 Ad3.K Ad3.K.GA
open scoped NumberField.AdeleRing Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MajIwaK
variable {K : Type} [Field K] [NumberField K]
namespace GlobalTheory.CompanionTheory.MajIwaK
theorem _root_.solution : ∀ (K : Type) [Field K] [NumberField K] (V : Submodule ℂ (Ad3.K.G3K K → ℂ)),
    Ad3.K.WhAK V → ∀ W ∈ V,
    ∀ β ∈ (Reduction.adelicBorel : Subgroup (Ad3.K.G3K K)), ∀ t1 t2 t3 : (𝔸[K])ˣ,
    (β : Matrix (Fin 3) (Fin 3) 𝔸[K]) 0 0 = t1 → (β : Matrix (Fin 3) (Fin 3) 𝔸[K]) 1 1 = t2 →
    (β : Matrix (Fin 3) (Fin 3) 𝔸[K]) 2 2 = t3 → ∀ k : Ad3.K.G3K K,
    ‖W (β * k)‖ = ‖W (Ad3.dg (t1 * t2⁻¹ * (t2 * t3⁻¹)) (t2 * t3⁻¹) 1 * k)‖ := by
  intro K _ _ V hV W hW β hβ t1 t2 t3 h1 h2 h3 k
  rw [eq_uni_mul_dg β hβ t1 t2 t3 h1 h2 h3, mul_assoc, hV.psi W hW, norm_mul, Circle.norm_coe,
    one_mul, dg_eq_scalar_mul t1 t2 t3, mul_assoc, hV.cen W hW]
end GlobalTheory.CompanionTheory.MajIwaK
