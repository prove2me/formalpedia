-- Prove2me | solution 1 for GlobalTheory.Mem.Th.exists_multTie
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:28:24.171534+00:00
-- url     : https://prove2.me/submissions/9c2f3255-aa13-4d4a-b74c-ea8451eb8d71

import Mathlib
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_b8.hex_67.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PlaceCharacterEqReferenceIff
import Definitions.hex_28.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BlockDetSingleBlockSecondEqOneOfLe
import Definitions.hex_72.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FiniteDimensionalModel
import Definitions.hex_3b.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLiftModelsOn
import Definitions.hex_be.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContDiffSetIntegralNat
import Definitions.hex_d4.hex_35.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RePosOfIsMultIP
import Definitions.hex_ef.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HcFiniteAndSchurMult
import Definitions.hex_0e.hex_84.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsIsAdelicChain
import Theorems.hex_ee.hex_00.Thm_GlobalTheory_Mem_Th_exists_lvlModel
import Theorems.hex_e9.hex_7e.Thm_GlobalTheory_Mem_Th_iota_withChain
import Theorems.hex_88.hex_f6.Thm_GlobalTheory_Mem_Th_exists_isAdelicChain
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_10.hex_27.Thm_GlobalTheory_IsSaturatedSubmodule_inf
import Theorems.hex_be.hex_1c.Thm_GlobalTheory_Mem_SideTie_eE_injective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes NumberField IsDedekindDomain MeasureTheory Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR
  Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum
open scoped InnerProductSpace TensorProduct
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Th
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
variable {R : RealDat D A Ks} {F : Face D A} {tup : T → D.what₂.Tup} {b : Bool} {EE : Type} [NormedAddCommGroup EE]
  [InnerProductSpace ℂ EE] [FiniteDimensional ℂ EE] {S : RowSide D EE}
attribute [instance] HChain.nSp HChain.iSp HChain.fSp
namespace GlobalTheory.Mem.Th
theorem _root_.solution (hF : GlobalTheory.Published.HarishChandraFinite) (hD : GlobalTheory.Published.CuspRapidDecay) (hM : R.IsModels) (hT : R.chain_Th)
    (hK : KeepsLevel R F b) (hinj : Function.Injective tup) (Y : SideTie R F tup b S) :
    ∃ (c : ∀ μ, HChain D.R.m EE (S.Amb μ)) (Y' : SideTie R F tup b (withChain S c)),
      Y'.eE = Y.eE ∧ Y'.eA = Y.eA ∧ (∀ μ, (withChain S c).iota μ = S.iota μ) ∧ Nonempty (MultTie Y') := by
  have key : ∀ μ, ∃ c : HChain D.R.m EE (S.Amb μ), (∀ t (h : tup t = μ), IsAdelicChain Y t (h ▸ c)) ∧
      ((∀ t, tup t ≠ μ) → c = chainOf S μ) := fun μ => by
    by_cases h : ∃ t, tup t = μ
    · obtain ⟨t, rfl⟩ := h
      obtain ⟨c, hc⟩ := exists_isAdelicChain Y hM.HE hK t fun j hj =>
        exists_lvlModel hF hD hM.inf hM.νY hM.νY' _ _ (inv_pos.2 (RealDat.nP_pos (F := F) b)) t j hj
      refine ⟨c, fun t' h => ?_, fun h => absurd rfl (h t)⟩
      obtain rfl := hinj h
      exact hc
    · exact ⟨chainOf S μ, fun t ht => absurd ⟨t, ht⟩ h, fun _ => rfl⟩
  choose c h1 h2 using key
  have hc : ∀ t, IsAdelicChain Y t (c (tup t)) := fun t => h1 _ t rfl
  refine ⟨c, sideOfChain Y hM.HE hT c hc, rfl, rfl, fun μ => ?_, ⟨multTieOfChain Y hM.HE hT c hc⟩⟩
  by_cases h : ∃ t, tup t = μ
  · obtain ⟨t, rfl⟩ := h
    exact LinearMap.ext fun x => Y.eE_injective (((sideOfChain Y hM.HE hT c hc).iota_tie t x).trans (Y.iota_tie t x).symm)
  · exact iota_withChain S c μ (h2 μ fun t ht => h ⟨t, ht⟩)
end GlobalTheory.Mem.Th
