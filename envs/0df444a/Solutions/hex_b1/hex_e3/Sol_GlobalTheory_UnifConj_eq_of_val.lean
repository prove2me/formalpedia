-- Prove2me | solution 1 for GlobalTheory.UnifConj.eq_of_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T23:34:13.883904+00:00
-- url     : https://prove2.me/submissions/a580d087-e64c-446d-a364-0d012009099b

import Mathlib
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_07.hex_c5.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_IndexExponentDegree
import Definitions.hex_f3.hex_09.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_EmbHInjective
import Definitions.hex_f9.hex_89.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsSupportedIdele
import Definitions.hex_3d.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFiniteAdeleBaseChangeEquiv
import Definitions.hex_6a.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsLocalIdele
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_5d.hex_40.Thm_Formalism_UG_P_afsplit_one_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.L2.DIV Formalism.L2.Ker
open TensorProduct Formalism.UG Formalism.UG.P
noncomputable section
open GlobalTheory GlobalTheory.UnifConj
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable (ι : AfE F E ≃+* FiniteAdeleRing (𝓞 E) E) (h1 : ∀ x : E, ι (x ⊗ₜ[F] 1) = algebraMap E _ x)
  (h2 : ∀ y, y ∈ RInt F E ↔ ∀ P : HeightOneSpectrum (𝓞 E), Valued.v (ι y P) ≤ 1)
  (h3 : ∀ (v : HeightOneSpectrum (𝓞 F)) (y : (AfE F E)ˣ),
    y ∈ Formalism.L2.DIV.suppAt E v ↔ ∀ P : HeightOneSpectrum (𝓞 E), P.under (𝓞 F) ≠ v → ι (y : AfE F E) P = 1)
include h2
namespace GlobalTheory.UnifConj
theorem _root_.solution {K : Type} [Field K] (ξ : Chr F E K) (v : HeightOneSpectrum (𝓞 F)) (hξ : inertAt E v ≤ ξ.ker)
    (y y' : (AfE F E)ˣ) (hy : y ∈ Formalism.L2.DIV.suppAt E v) (hy' : y' ∈ Formalism.L2.DIV.suppAt E v)
    (h : ∀ P : HeightOneSpectrum (𝓞 E), Valued.v (ι (y : AfE F E) P) = Valued.v (ι (y' : AfE F E) P)) :
    ξ y = ξ y' := by
  have key : ∀ a b : (AfE F E)ˣ,
      (∀ P : HeightOneSpectrum (𝓞 E), Valued.v (ι (a : AfE F E) P) = Valued.v (ι (b : AfE F E) P)) →
      ((a * b⁻¹ : (AfE F E)ˣ) : AfE F E) ∈ RInt F E := by
    intro a b hab
    rw [h2]
    intro P
    rw [Units.val_mul, map_mul, afsplit_mul_apply, map_mul, hab, ← map_mul, ← afsplit_mul_apply, ← map_mul,
      Units.mul_inv, map_one, afsplit_one_apply, map_one]
  have hm : y * y'⁻¹ ∈ inertAt E v := by
    have k2 : (((y * y'⁻¹)⁻¹ : (AfE F E)ˣ) : AfE F E) ∈ RInt F E := by
      rw [mul_inv_rev, inv_inv]
      exact key y' y fun P => (h P).symm
    exact Subgroup.mem_inf.2 ⟨⟨key y y' h, k2⟩, mul_mem hy (inv_mem hy')⟩
  have := hξ hm
  rwa [MonoidHom.mem_ker, map_mul, map_inv, mul_inv_eq_one] at this
end GlobalTheory.UnifConj
