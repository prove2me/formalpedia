-- Prove2me | solution 1 for GlobalTheory.LowRow.baseLinks_of_prims
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T10:21:42.456958+00:00
-- url     : https://prove2.me/submissions/b1ce8776-24f1-47b0-ad1c-1c03bb9318e7

import Definitions.hex_c5.hex_59.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalDegreeUpperC
import Definitions.hex_52.hex_43.Def_Formalism_LocalToGlobal_IndefiniteReal_BaseLiftsPackageOfPrimitiveLinks
import Definitions.hex_7f.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RealisedChainTorusEq
import Definitions.hex_62.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CharacterUpdateOfWeakRealisation
import Definitions.hex_41.hex_1d.Def_Formalism_LocalToGlobal_IndefiniteReal_PackageFromPrimitiveStatements
import Definitions.hex_cf.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitPartBaseLinksOfPrimitiveRows
import Theorems.hex_2c.hex_d3.Thm_Formalism_IndefR_Links_RealDat3_characterisation_of_weak
import Theorems.hex_6b.hex_30.Thm_Formalism_IndefR_Links_complex_data_conditions_base_level_of_primitive_links
import Theorems.hex_7e.hex_5a.Thm_Formalism_L2_DIV_ChainTie_chain
import Theorems.hex_8c.hex_28.Thm_Formalism_L2_DIV_FirstCols_chain
import Theorems.hex_bd.hex_a1.Thm_GlobalTheory_CharRealise_toCx3_eq_one
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Formalism.L2.Pj Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.IndefiniteRowSideFullHecke.TwistedLevelValues GlobalTheory.AdelicScalar GlobalTheory.LiftRows GlobalTheory.LowRow
open Formalism.IndefR.Cx GlobalTheory.BigOn
set_option maxHeartbeats 4000000
namespace GlobalTheory.LowRow
theorem _root_.solution : ∀ {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 I0 T0 : Type} {A3 : FamIn3 D.what₂.LL G Pl0 I0 (List ℕ) T0 D.R.m} {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat3 D A3 Ks) (F : Face3 D A3), ∀ s : ℕ, A3.fam3.Ok3 s → A3.fam3.TypesSep3 → R.WeakCharacterisation F → R.toRealDat.ExAt → PrimRows3 R F → (∀ i, R.phs i = 1) → GlobalTheory.Hk3.Core R.toRealDat F.lv2 ∧ A3.A.fam.Ok s ∧ BaseLinks R.toRealDat F.lv2 := by
  intro D G _ _ Pl0 I0 T0 A3 Ks _ _ _ R F s hOk hsep hC hE hP hph
  have c := RealDat3.characterisation_of_weak hC hE
  have hR := complex_data_conditions_base_level_of_primitive_links hOk hsep hC hP
  refine ⟨⟨c.lev, c.grp, c.fam, c.models, c.chain, c.thP⟩, hOk.ok2, ?_, ?_, ?_⟩
  · have h := hR.lifts0.1
    rw [GlobalTheory.CharRealise.toCx3_eq_one R F hph] at h
    exact h
  · have h := hR.ratTh
    rw [GlobalTheory.CharRealise.toCx3_eq_one R F hph] at h
    exact h
  · have h := hR.proviso0
    rw [GlobalTheory.CharRealise.toCx3_eq_one R F hph] at h
    exact h
end GlobalTheory.LowRow
