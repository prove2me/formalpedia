-- Prove2me | solution 2 for GlobalTheory.LevelHecke.map_glE
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T11:47:49.919647+00:00
-- url     : https://prove2.me/submissions/261a855b-d3f4-46c6-9902-0db58fb9c11f

import Mathlib
import Definitions.hex_34.hex_27.Def_Formalism_LocalToGlobal_GroupLattices_DownNaturalLevelZero
import Definitions.hex_6d.hex_12.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PRLocV
import Definitions.hex_cf.hex_79.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwLocBases
import Definitions.hex_6e.hex_99.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwLcInt
import Definitions.hex_36.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GlESymmApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LevelHecke
open Formalism.BasicNotions Formalism.L2.Forms Formalism.UG Formalism.L2.GlobalTheoryTheory.LocalLatticeBases NumberField IsDedekindDomain Matrix Classical
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {T f : ℕ} {bad : Set (HeightOneSpectrum (𝓞 F))}
theorem solution (γ : GL (Fin n) E) (L : Submodule (𝓞 E) (Fin n → E)) :
    L.map (glE γ : (Fin n → E) →ₗ[𝓞 E] (Fin n → E)) = mulLat γ.1 L := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
