-- Prove2me | solution 1 for GlobalTheory.LFCompare.pins_of_ioLF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-05T20:44:24.847108+00:00
-- url     : https://prove2.me/submissions/0c24c7f6-7e3d-4b24-83b4-b2fc7783a0a6

import Mathlib
import Definitions.hex_65.hex_22.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThClassPinsRec
import Definitions.hex_24.hex_84.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_CoefficientSpaceWeights
import Definitions.hex_5b.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ThetaLetterEquivConjugate
import Definitions.hex_78.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_GeneralLinearGroupCharEqOneOfDetEqOne
import Definitions.hex_65.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FiniteNotIsUnitOneAddSmul
import Definitions.hex_8d.hex_53.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_EqZeroOfMul
import Definitions.hex_da.hex_43.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIoLFRecIff
import Theorems.hex_6c.hex_b2.Thm_GlobalTheory_LFCompare_isPartFam_of_tie
import Theorems.hex_43.hex_a4.Thm_GlobalTheory_LFCompare_weight_eq_of_tie
import Theorems.hex_d7.hex_a4.Thm_GlobalTheory_LFCompare_scalar_eq_vacChar
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LFCompare
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor NumberField MvPolynomial Formalism.BasicNotions Formalism.L2.Pj Formalism.L2.DIV
open GlobalTheory.IndefiniteRowSideFullHecke.CoefficientSpaceWeights
open scoped Matrix
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
variable {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {l : Level H} (Dw : Datum H) (c : Coeff l) (n : ℕ)
  {a : (E →+* ℂ) × ℕ → ℕ}
namespace GlobalTheory.LFCompare
theorem _root_.solution {Ix : Type} [Fintype Ix] (e : Ix ≃ Psi H) (a : (E →+* ℂ) × ℕ → ℕ) (lam : Ix → DomWeight n)
    (io : VVc c lam →ₗ[c.F] MvPolynomial (LtN Dw n) c.F) (hw : VVc c lam) (cga : Matrix (Fin n) (Fin n) E → c.F)
    (hok : hwOK c lam hw) (h : IoLF (Dw := Dw) c a io (rhoM c (fun x => embF c (e x).1) lam) cga
      (nab0M c (fun x => embF c (e x).1) lam) hw (pG (Dw := Dw) c a n)) :
    ∃ (ha : IsPartFam Dw a) (d : Psi H → ℤ), (lam = fun x => lamP Dw n ha d (e x)) ∧
      ∀ γ : Matrix (Fin n) (Fin n) E, γᴴ * γ = 1 → cga γ = vacChar c n d γ := by
  have ha := isPartFam_of_tie hok h
  obtain ⟨d, hd⟩ := weight_eq_of_tie e ha hok h
  exact ⟨ha, d, hd, scalar_eq_vacChar e ha d hd hok h⟩
end GlobalTheory.LFCompare
