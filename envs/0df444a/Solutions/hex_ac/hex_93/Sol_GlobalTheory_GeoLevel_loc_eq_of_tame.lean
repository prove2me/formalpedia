-- Prove2me | solution 1 for GlobalTheory.GeoLevel.loc_eq_of_tame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T06:21:16.84262+00:00
-- url     : https://prove2.me/submissions/b7d66803-eca5-4bab-85dd-656588cf9a29

import Mathlib
import Definitions.hex_30.hex_4a.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksDefs
import Definitions.hex_ae.hex_ef.Def_Formalism_LocalToGlobal_ProjectiveLattices_FamilyUniformisationBasePointOrthogonalBis
import Definitions.hex_c5.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteIdeleExistsLocalApprox
import Definitions.hex_b8.hex_70.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFinitePlaceIdempotentBaseChangeAdeles
import Definitions.hex_d4.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsBaseChangeFiniteAdeleRingEquiv
import Definitions.hex_89.hex_56.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeCharEqProdLocalComponentsApproximating
import Definitions.hex_8b.hex_55.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsNormOneRootCongruentOddHostField
import Definitions.hex_cb.hex_04.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CharacterAtDetRootCongOneOddEqOne
import Definitions.hex_d7.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdempotentMulEqZeroOfOrthogonal
import Definitions.hex_ce.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetReducedBlockEqResidueDet
import Theorems.hex_89.hex_86.Thm_Formalism_L2_Col_sub_mul
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj Formalism.IndefR.Links
  Formalism.L2.JoinChr Formalism.L2.Host Formalism.L2.DIV Formalism.IndefR.Lev
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.GeoLevel
variable {D : D7}
namespace GlobalTheory.GeoLevel
theorem _root_.solution {χ : HChar D.host.E} {P : Pl D.host.E} (ht : χ.TameAt P) {s t : (P.adicCompletion D.host.E)ˣ}
    (hs : IsUnitAt P s) (h : Valued.v ((s : P.adicCompletion D.host.E) - t) ≤ WithZero.exp (-1 : ℤ)) :
    χ.loc P t = χ.loc P s := by
  have hs' : Valued.v ((s⁻¹ : (P.adicCompletion D.host.E)ˣ) : P.adicCompletion D.host.E) = 1 := by
    rw [Units.val_inv_eq_inv_val, map_inv₀, hs, inv_one]
  have e : ((t * s⁻¹ : (P.adicCompletion D.host.E)ˣ) : P.adicCompletion D.host.E) - 1 =
      -(((s : P.adicCompletion D.host.E) - t) * (s⁻¹ : (P.adicCompletion D.host.E)ˣ)) := by
    rw [sub_mul, Units.mul_inv, Units.val_mul]; ring
  have h1 : Valued.v (((t * s⁻¹ : (P.adicCompletion D.host.E)ˣ) : P.adicCompletion D.host.E) - 1) ≤ WithZero.exp (-1 : ℤ) := by
    rw [e, Valuation.map_neg, map_mul, hs', mul_one]; exact h
  have h2 : IsUnitAt P (t * s⁻¹) := by
    have h3 := Valuation.map_one_add_of_lt Valued.v (h1.trans_lt (by
      rw [← WithZero.exp_zero]; exact WithZero.exp_lt_exp.2 (by norm_num)))
    rwa [add_sub_cancel] at h3
  have := ht _ h2 h1
  rwa [map_mul, map_inv, mul_inv_eq_one] at this
end GlobalTheory.GeoLevel
