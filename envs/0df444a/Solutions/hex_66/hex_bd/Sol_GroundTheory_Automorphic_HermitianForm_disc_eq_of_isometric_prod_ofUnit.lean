-- Prove2me | solution 1 for GroundTheory.Automorphic.HermitianForm.disc_eq_of_isometric_prod_ofUnit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-25T05:53:31.007795+00:00
-- url     : https://prove2.me/submissions/6085766a-d33d-4439-a298-e694355371e8

import Mathlib
import Definitions.hex_42.hex_bc.Def_GroundTheory_AutomorphicForms_HermitianDisc
import Definitions.hex_63.hex_84.Def_GroundTheory_AutomorphicForms_HermitianWittExtension
import Definitions.hex_c8.hex_74.Def_GroundTheory_AutomorphicForms_HermitianSplit
import Definitions.hex_a4.hex_eb.Def_GroundTheory_LocalFields_HerbrandLocal
import Definitions.hex_0c.hex_c8.Def_GroundTheory_LocalFields_FiniteExtension
import Definitions.hex_c7.hex_99.Def_GroundTheory_LocalFields_UnramifiedHensel
import Definitions.hex_49.hex_8c.Def_GroundTheory_AutomorphicForms_HermitianClassification
import Theorems.hex_a3.hex_4c.Thm_GroundTheory_Automorphic_HermitianForm_Isometric_disc_eq
import Theorems.hex_6c.hex_04.Thm_GroundTheory_Automorphic_HermitianForm_disc_eq
import Theorems.hex_1c.hex_44.Thm_GroundTheory_Automorphic_HermitianForm_disc_ofUnit
import Theorems.hex_2e.hex_28.Thm_GroundTheory_Automorphic_HermitianForm_disc_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open Module GroundTheory.LocalField ValuativeRel IsLocalRing Polynomial
variable (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
variable {F}
variable {E : Type*} [Field E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
  [Algebra.IsSeparable F E]
open GroundTheory.Automorphic.HermitianForm
variable {V V' : Type*} [AddCommGroup V] [Module E V] [AddCommGroup V'] [Module E V']
namespace GroundTheory.Automorphic.HermitianForm
theorem _root_.solution [FiniteDimensional E V] (h : HermitianForm F E V)
    {W : Submodule E V} {h₀ : HermitianForm F E W} {a : Fˣ}
    (H : Isometric ((ofUnit (E := E) a).prod h₀) h) :
    h.disc = QuotientGroup.mk a * h₀.disc := by
  rw [← H.disc_eq, disc_prod, disc_ofUnit]
end GroundTheory.Automorphic.HermitianForm
