-- Prove2me | solution 1 for GlobalTheory.TwU.chi_toMoved
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T05:57:20.861614+00:00
-- url     : https://prove2.me/submissions/2e1266a4-ae89-4fa2-b6d6-7d8a0a96d8ba

import Mathlib
import Definitions.hex_df.hex_92.Def_Formalism_LocalToGlobal_HermitianForms_TiedTwGen
import Definitions.hex_c4.hex_19.Def_Formalism_LocalToGlobal_Columns_RecLevelTop
import Definitions.hex_3e.hex_08.Def_Formalism_SharpRestriction_GrowthBounds_ChartedClasses_ToLEInvApply
import Definitions.hex_4e.hex_df.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MemStabGLAdeleIff
import Definitions.hex_50.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_MemMoveLevUloc
import Theorems.hex_cf.hex_c3.Thm_GlobalTheory_TwU_moveLev_chi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TwU
open NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.UG Formalism.L2.Forms Formalism.L2.PairingIndexBounds.F Formalism.MainNotions.G.KAat
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {T f : ℕ} {bad : Set (HeightOneSpectrum (𝓞 F))}
  (S : StepLevel F E σ J T f bad)
variable {S} (k : basePts S)
theorem solution (κ : S.U) : (moveLev k).chi (toMoved k κ) = S.chi κ := by
  rw [moveLev_chi]
  congr 1
  apply Subtype.ext
  show k.1 * (k.1⁻¹ * κ.1 * k.1) * k.1⁻¹ = κ.1
  group
