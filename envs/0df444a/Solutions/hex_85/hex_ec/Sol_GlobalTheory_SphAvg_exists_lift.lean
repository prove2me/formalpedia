-- Prove2me | solution 1 for GlobalTheory.SphAvg.exists_lift
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:17:12.06672+00:00
-- url     : https://prove2.me/submissions/fc9d18c8-826f-47ab-b9b6-b01fd6c2c8ff

import Mathlib
import Definitions.hex_82.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ConjSplit
import Definitions.hex_78.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsAdelicUnitaryTrivialOutsideSplitPlaceLocEq
import Definitions.hex_3e.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeDoubleCosetOperatorsStandardFacts
import Definitions.hex_67.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsParahoricTypeVectorAtConjugatePlace
import Definitions.hex_d4.hex_15.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SplitPlaceFixedVectorSumSphericalImages
import Theorems.hex_d3.hex_92.Thm_GlobalTheory_ConjParahoric_isEquiv_of_continuous
import Theorems.hex_68.hex_f2.Thm_GlobalTheory_HeckeStdFacts_mem_Umax_of_loc
import Theorems.hex_4c.hex_f2.Thm_GlobalTheory_SplitLift_exists_trivOutside_loc_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting NumberField IsDedekindDomain Polynomial
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.SphAvg
open GlobalTheory.SplitWeil
variable {L : Type} [Field L] [NumberField L] [IsCMField L]
theorem solution {n : ℕ} (s : SplitPlace L)
    (i : s.v.adicCompletion (maximalRealSubfield L) ≃+* s.w.adicCompletion L) (hi : Continuous i)
    (y : GL (Fin n) (s.w.adicCompletion L)) (hy : y ∈ KO (s.w.adicCompletion L) (Fin n)) :
    ∃ κ : GAf L n, κ ∈ Umax L n ∧ TrivOutside {s.v} κ ∧
      Matrix.GeneralLinearGroup.map i.toRingHom (s.loc n κ) = y := by
  have hE := GlobalTheory.ConjParahoric.isEquiv_of_continuous i hi
  have hle : ∀ x, ValuativeRel.valuation (s.w.adicCompletion L) x ≤ 1 → Valued.v (i.symm x) ≤ 1 :=
    fun x hx => (Valuation.isEquiv_iff_val_le_one.1 hE).2 hx
  obtain ⟨u, rfl⟩ := hy
  set M := Matrix.GeneralLinearGroup.map i.symm.toRingHom
    (Matrix.GeneralLinearGroup.map (algebraMap _ (s.w.adicCompletion L)) u) with hM
  obtain ⟨κ, hκ, hloc⟩ := GlobalTheory.SplitLift.exists_trivOutside_loc_eq n s M
  refine ⟨κ, GlobalTheory.HeckeStdFacts.mem_Umax_of_loc s κ hκ ?_ ?_, hκ, ?_⟩
  · intro a b
    rw [hloc]
    exact hle _ (u.val a b).2
  · intro a b
    rw [map_inv, hloc, hM, ← map_inv, ← map_inv]
    exact hle _ ((u⁻¹).val a b).2
  · rw [hloc, hM]
    ext a b
    simp
