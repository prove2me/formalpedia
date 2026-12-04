-- Prove2me | solution 1 for GlobalTheory.OntoChain.leafLevelSq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T12:07:31.276911+00:00
-- url     : https://prove2.me/submissions/2881e7ac-101e-4054-96fe-5869260b6d94

import Mathlib
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_ce.hex_7c.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_ONLeaves
import Definitions.hex_cc.hex_61.Def_Formalism_LocalToGlobal_Divisibility_LiftLatLemmas
import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_e9.hex_1a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LiftWeightComplexPointEqTwist
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj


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
open NumberField IsDedekindDomain Module
open GlobalTheory GlobalTheory.OntoChain
open Formalism.BasicNotions Formalism.DivisionValues Formalism.EigenvalueLevelCeiling Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Cx
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks) (F : Face D A)
variable (c : OnConst) (a : ChainArgs D.what₂.LL (Fin D.R.m) R.nW)
variable {R F}
variable {s : ℕ}
namespace GlobalTheory.OntoChain
theorem _root_.solution (h : R.grp_record) : LeafLevelSq (onOf R F c a) (Res R) D.R.f := by
  classical
  obtain ⟨-, plg, iso, -⟩ := h
  have hc : ∀ kv, Fintype.card (Res R (plg kv)) = D.host.g kv.1 := fun kv => by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_congr (iso kv).toEquiv, Nat.card_zmod]
  have hinj : Function.Injective D.host.g := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd hij D.host.g_ne
    · exact absurd hij.symm D.host.g_ne
    · rfl
  have hn : ∀ i, (Finset.univ.filter fun v => Fintype.card (Res R v) = D.host.g i).card = D.R.f := by
    intro i
    rw [← D.nd.card_PlG i, ← Fintype.card_subtype]
    refine (Fintype.card_congr (Equiv.ofBijective (fun w : D.nd.PlG i => (⟨plg ⟨i, w⟩, hc ⟨i, w⟩⟩ :
      {v // Fintype.card (Res R v) = D.host.g i})) ⟨fun x y hxy => ?_, fun v => ?_⟩)).symm
    · exact eq_of_heq (Sigma.mk.inj (plg.injective (congrArg Subtype.val hxy))).2
    · obtain ⟨v, hv⟩ := v
      obtain ⟨⟨i', w⟩, rfl⟩ := plg.surjective v
      obtain rfl : i' = i := hinj ((hc ⟨i', w⟩).symm.trans hv)
      exact ⟨w, rfl⟩
  refine ⟨D.host.g_prime 0, D.host.g_prime 1, D.host.g_ne, fun v => ?_, hn 0, hn 1⟩
  obtain ⟨⟨i, w⟩, rfl⟩ := plg.surjective v
  rw [hc]
  fin_cases i
  · exact Or.inl rfl
  · exact Or.inr rfl
end GlobalTheory.OntoChain
