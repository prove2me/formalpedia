-- Prove2me | solution 1 for GlobalTheory.KZ.ES.Exact.normal_levF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T16:20:17.827775+00:00
-- url     : https://prove2.me/submissions/c4399405-31a3-41d5-b983-3f8c3f73cb31

import Mathlib
import Definitions.hex_a3.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DiagMod
import Definitions.hex_f3.hex_01.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModularFunctionTowerIntegrality
import Definitions.hex_f7.hex_06.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ValuationSubringGaloisStableOfKummerStatement
import Definitions.hex_93.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RootFFiniteGaloisIsPGroupStatement
import Definitions.hex_43.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GaussValuationUniqueOnLthRootLevelFieldsStatement
import Definitions.hex_65.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemModularUnitsOfRootMemKummerAdjoinStatement
import Definitions.hex_51.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsPowOfGaussValuationCongrOneAlmostAllPrimes
import Theorems.hex_b5.hex_de.Thm_GlobalTheory_KZ_ES_Exact_mem_levF
import Theorems.hex_6d.hex_f1.Thm_GlobalTheory_DvrModel_isIntegral
import Theorems.hex_19.hex_f2.Thm_GlobalTheory_IsGradedMap_codRestrict
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_2b.hex_3f.Thm_GlobalTheory_KZ_ES_RootGal_mem_levF
import Theorems.hex_25.hex_89.Thm_GlobalTheory_KZ_ES_lev_jK
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ GlobalTheory.KZ.ES
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.ES GlobalTheory.KZ.ES.Exact
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ε : Ω →+* ℂ}
namespace GlobalTheory.KZ.ES.Exact
theorem _root_.solution (X : Tower Ω ε) (M : ℕ) : Normal (levF X M) (AlgebraicClosure X.K) := by
  let A := IntermediateField.adjoin Ω {X.jK}
  have hA : A ≤ levK X M := IntermediateField.adjoin_le_iff.2 (Set.singleton_subset_iff.2 (lev_jK X M))
  haveI : Algebra.IsAlgebraic A X.K := ⟨X.alg_j⟩
  haveI : Algebra.IsAlgebraic A (AlgebraicClosure X.K) := Algebra.IsAlgebraic.trans A X.K _
  let φ : A →+* levF X M := (algebraMap A (AlgebraicClosure X.K)).codRestrict (levF X M)
    fun a => (mem_levF X M _).2 ⟨a, hA a.2, rfl⟩
  haveI : Algebra.IsAlgebraic (levF X M) (AlgebraicClosure X.K) := ⟨fun x =>
    (IsIntegral.map_of_comp_eq φ (RingHom.id _) rfl (Algebra.IsIntegral.isIntegral (R := A) x)).isAlgebraic⟩
  haveI : IsAlgClosure (levF X M) (AlgebraicClosure X.K) := ⟨inferInstance, inferInstance⟩
  infer_instance
end GlobalTheory.KZ.ES.Exact
