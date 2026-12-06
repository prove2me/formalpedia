-- Prove2me | solution 1 for GlobalTheory.HkFam.IndexZero.exists_admissible_kernel_scheme
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T22:14:02.01857+00:00
-- url     : https://prove2.me/submissions/f5d198b0-35a4-409e-8fdd-4e1f936b0859

import Mathlib
import Definitions.hex_bd.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_KerScheme
import Definitions.hex_7d.hex_63.Def_Development_AbelianVarietyTheory_Counterexamples_ModuliSurvey_HeckeKerZero
import Definitions.hex_8b.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ObjMapIdCompCancel
import Definitions.hex_12.hex_22.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsIsHeckeIsog
import Definitions.hex_d4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ClsLinCombSingle
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_5f.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsModuliNonemptyPositiveDim
import Definitions.hex_55.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ObjIsAbelianSchemeDimRigidifiedSym
import Definitions.hex_36.hex_49.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsReducedIsNormalSchemeIsLocallyNoetherianOfSmoo
import Definitions.hex_e5.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSabCancel
import Definitions.hex_1b.hex_48.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsSplitPrimeOutsideLevel
import Definitions.hex_ad.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_ExistsAdmissibleKernelScheme
import Theorems.hex_b1.hex_f6.Thm_GlobalTheory_HkFam_IndexZero_exists_adm
import Theorems.hex_42.hex_c8.Thm_GlobalTheory_HkFam_IndexZero_exists_kerScheme
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
noncomputable section
open GlobalTheory GlobalTheory.HkFam
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
variable {S : Scheme.{0}} {s : S ⟶ Sp (KA l)}
open GlobalTheory.HkFam.IndexZero
open GlobalTheory.HeckeKerModel
theorem solution (hr : 1 ≤ D.p + D.q) (l : Level H) :
    ∃ (P : Ideal (𝓞 E)) (p : ℕ) (Xo : Moduli D l) (Z : KerScheme Xo P p 0) (z : Sp ℂ ⟶ Z.Hk) (y : Sp ℂ ⟶ Xo.X)
      (C : Subgroup (Over.mk y ⟶ Xo.univ.t.G)), admitted l P p ∧ Z.Carries z y C ∧ C ≠ ⊥ := by
  obtain ⟨P, p, h⟩ := exists_adm l
  obtain ⟨Xo, Z, z, y, C, h1, h2⟩ := exists_kerScheme hr l P h.2.2.1.pos
  refine ⟨P, p, Xo, Z, z, y, C, h, h1, fun hC => ?_⟩
  rw [hC, Subgroup.card_bot] at h2
  have h3 : 2 ≤ Module.finrank ℚ E := by
    have := NumberField.IsTotallyComplex.finrank E
    have : 0 < Module.finrank ℚ E := Module.finrank_pos
    omega
  have h4 : 0 < Module.finrank ℚ E / 2 * (D.p + D.q) := Nat.mul_pos (by omega) hr
  exact (Nat.one_lt_pow (by omega) h.2.2.1.one_lt).ne h2
