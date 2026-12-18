-- Prove2me | solution 1 for GlobalTheory.UPoinc.exists_uSetup_ideal_over_component
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-18T05:28:06.818211+00:00
-- url     : https://prove2.me/submissions/7807a993-c084-41e8-a1f7-f07895b1bdf1

import Mathlib
import Definitions.hex_91.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UValThruTopOfDisjoint
import Definitions.hex_47.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUSetupProj
import Definitions.hex_ee.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGenericPointClosureEqOfIsClopen
import Definitions.hex_28.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsLastBis
import Definitions.hex_f6.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryExistsNormalModelEffCartierAlongTraitsStatement
import Definitions.hex_47.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIdealSheafDescendingDivisorPowerStatement
import Definitions.hex_37.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvalZRam
import Definitions.hex_ab.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryThetaSetupIdealOverComponent
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_49.hex_78.Thm_GlobalTheory_T_exists_idealSheaf_descending_divisor_power
import Theorems.hex_6b.hex_1b.Thm_GlobalTheory_T_unitary_exists_normalModel_effCartier_along_traits
import Theorems.hex_cf.hex_58.Thm_GlobalTheory_UPoinc_GSetup_exists_uSetup_proj
import Theorems.hex_36.hex_06.Thm_GlobalTheory_UPoinc_exists_genericPoint_closure_eq_of_isClopen
import Theorems.hex_59.hex_56.Thm_GlobalTheory_UPoinc_ideal_orders_of_proper_model
import Theorems.hex_e0.hex_ad.Thm_GlobalTheory_UnramSub_range
import Theorems.hex_db.hex_37.Thm_GlobalTheory_ZH_WeightBound_support
import Theorems.hex_46.hex_18.Thm_P2M_GlobalTheory_UPoinc_USetup_range___eq_517cf09f315f


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZH GlobalTheory.Poinc
open scoped CategoryTheory.Obj
open GlobalTheory.UPoinc
open GlobalTheory
open Classical
namespace _root_.GlobalTheory.UPoinc
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H), 1 ≤ Dw.p + Dw.q → ∀ φ : InvFun (𝓞 E), IsPolFan H.bar (min Dw.p Dw.q) φ → ∀ (l : Geo.Tor.Level H) (Xo : Moduli Dw l) (c : Coeff l) (C : UCompact Xo c) (A : Set C.Z), IsClopen A → IsIrreducible A → (A ∩ Set.range C.i).Nonempty → ∃ (X₁ : USetup C) (ι : ℕ) (J₁ : X₁.M.Z.IdealSheafData), 1 ≤ ι ∧ Set.range X₁.π = A ∧ (∀ x ∈ J₁.support, X₁.π x ∉ Set.range C.i) ∧ UValThru Xo c C.i X₁.π Set.univ φ J₁ ι := by
  intro E _ _ _ H Dw hpq φ hφ l Xo c C A hAc hAi hAm
  obtain ⟨η, hη, hcl⟩ := GlobalTheory.UPoinc.exists_genericPoint_closure_eq_of_isClopen E H Dw hpq l Xo c C A hAc hAi hAm
  obtain ⟨X₁, -, hpr, hX₁⟩ := GlobalTheory.UPoinc.GSetup.exists_uSetup_proj E H Dw hpq l Xo c C η hη 0
  have hr := GlobalTheory.UPoinc.USetup.range_π_eq E H Dw hpq l Xo c C X₁ η A hX₁ hcl
  obtain ⟨ι, Y, πY, D, hι, hhom, hprop, hnY, hsupp, hord⟩ := GlobalTheory.T.unitary_exists_normalModel_effCartier_along_traits E H Dw hpq φ hφ l Xo c C X₁ hpr
  obtain ⟨ι', J₁, hι', hsupp', hord'⟩ := GlobalTheory.T.exists_idealSheaf_descending_divisor_power E H Dw hpq φ hφ l Xo c C X₁ ι Y πY D hι hhom hprop hnY hsupp hord
  obtain ⟨hs, ho⟩ := GlobalTheory.UPoinc.ideal_orders_of_proper_model E H Dw hpq φ hφ l Xo c C X₁ Y πY hhom hprop ι' J₁ hsupp' hord'
  exact ⟨X₁, ι', J₁, hι', hr, hs, ho⟩
end _root_.GlobalTheory.UPoinc
