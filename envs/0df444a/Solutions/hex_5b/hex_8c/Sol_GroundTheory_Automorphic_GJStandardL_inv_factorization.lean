-- Prove2me | solution 1 for GroundTheory.Automorphic.GJStandardL.inv_factorization
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:07:11.623213+00:00
-- url     : https://prove2.me/submissions/6fc0ff93-ad5b-48a3-a501-b9f90bec6fee

import Mathlib
import Definitions.hex_c7.hex_1f.Def_GroundTheory_AutomorphicForms_GL2_GJStandardLEngine
import Definitions.hex_16.hex_45.Def_GroundTheory_AutomorphicForms_GL2_GJStandardLDual
import Definitions.hex_dc.hex_bc.Def_GroundTheory_AutomorphicForms_GL2_GJStandardLFourier
import Definitions.hex_4a.hex_ee.Def_GroundTheory_AutomorphicForms_GL2_GJStandardL
import Theorems.hex_3f.hex_f6.Thm_GroundTheory_Automorphic_GJStandardL_archComp_inv
import Theorems.hex_ad.hex_45.Thm_GroundTheory_Automorphic_GJStandardL_localComp_inv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Set Topology IsDedekindDomain NumberField NumberField.mixedEmbedding
open scoped NumberField.AdeleRing RestrictedProduct SchwartzMap Classical ENNReal NNReal
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GJStandardL
open GodementJacquet GLnLocal
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
  {V : HeightOneSpectrum (𝓞 K) → Type*} [∀ v, AddCommGroup (V v)] [∀ v, Module ℂ (V v)]
namespace GroundTheory.Automorphic.GJStandardL
theorem _root_.solution {f : AdelicGLn.AdelicGL K n → ℂ}
    (π : ∀ v, Representation ℂ (GL (Fin n) (v.adicCompletion K)) (V v)) (ξ : ∀ v, V v)
    (ℓ : ∀ v, Module.Dual ℂ (V v)) (fi : AdelicGLn.InfiniteAdelicGL K n → ℂ)
    (hf : ∀ g, f g = fi (archComp K n g) *
      ∏ᶠ v : HeightOneSpectrum (𝓞 K), Parabolic.matrixCoeff (F := v.adicCompletion K) (π v) (ξ v) (ℓ v)
        (localComp n v g)) (g : AdelicGLn.AdelicGL K n) :
    f g⁻¹ = (fun x ↦ fi x⁻¹) (archComp K n g) *
      ∏ᶠ v : HeightOneSpectrum (𝓞 K), Parabolic.matrixCoeff (F := v.adicCompletion K)
        (Representation.dual (π v)) (ℓ v) (Module.Dual.eval ℂ (V v) (ξ v)) (localComp n v g) := by
  rw [hf, archComp_inv]
  simp_rw [localComp_inv]
  rfl
end GroundTheory.Automorphic.GJStandardL
