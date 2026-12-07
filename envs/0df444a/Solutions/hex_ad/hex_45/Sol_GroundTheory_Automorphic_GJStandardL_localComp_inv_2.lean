-- Prove2me | solution 2 for GroundTheory.Automorphic.GJStandardL.localComp_inv
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T09:22:34.565482+00:00
-- url     : https://prove2.me/submissions/d4d60e53-d0f2-44bc-86ec-211599851592

import Mathlib
import Definitions.hex_c7.hex_1f.Def_GroundTheory_AutomorphicForms_GL2_GJStandardLEngine
import Definitions.hex_16.hex_45.Def_GroundTheory_AutomorphicForms_GL2_GJStandardLDual
import Definitions.hex_dc.hex_bc.Def_GroundTheory_AutomorphicForms_GL2_GJStandardLFourier
import Definitions.hex_4a.hex_ee.Def_GroundTheory_AutomorphicForms_GL2_GJStandardL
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
theorem solution (v : HeightOneSpectrum (𝓞 K)) (g : AdelicGLn.AdelicGL K n) :
    localComp n v g⁻¹ = (localComp n v g)⁻¹ := by 
  first | rfl | exact map_inv₀ _ _ | exact map_inv _ _ | exact map_div₀ _ _ _ | exact map_div _ _ _ | (ext; simp) | simp | simp_all | ring | omega
