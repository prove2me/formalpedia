-- Prove2me | solution 1 for GlobalTheory.St.G.SpanMoved.mem_of_coprime_smul
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T19:33:21.395481+00:00
-- url     : https://prove2.me/submissions/711d083c-fe5a-4a4a-9f50-4bda2f6b49b6

import Mathlib
import Definitions.hex_a9.hex_84.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LevelMatchIff
import Definitions.hex_66.hex_a4.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FrLink
import Definitions.hex_ac.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicColumnLatticeEqSpanPartTransportedFrameStatement
import Definitions.hex_e7.hex_cd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LevelSubgroupCharacterUnitary
import Definitions.hex_34.hex_33.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHAlg
import Definitions.hex_b6.hex_db.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MovedTypeVectorsSpanFixedLatticeVectorModLevel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.ColDict GlobalTheory.St GlobalTheory.St.G
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.St GlobalTheory.St.G GlobalTheory.St.G.SpanMoved
theorem solution (I : AutInst) (g n : ℕ) (hn : Nat.Coprime n g)
    (T : Submodule (IntAf I.F I.E) (VA I)) (hT : mL I g ≤ T) {v : VA I} (hv : v ∈ I.Lf)
    (hnv : (n : I.E ⊗[I.F] Af I.F) • v ∈ T) : v ∈ T := by
  have hg : (g : ℤ) • v ∈ T := by
    have h : (g : I.E ⊗[I.F] Af I.F) • v ∈ mL I g := Submodule.subset_span ⟨v, hv, rfl⟩
    rw [Nat.cast_smul_eq_nsmul] at h
    rw [natCast_zsmul]
    exact hT h
  have hn' : (n : ℤ) • v ∈ T := by
    rw [Nat.cast_smul_eq_nsmul] at hnv
    rw [natCast_zsmul]
    exact hnv

  have key : v = Nat.gcdA n g • ((n : ℤ) • v) + Nat.gcdB n g • ((g : ℤ) • v) := by
    rw [smul_smul, smul_smul, ← add_smul, mul_comm (Nat.gcdA n g), mul_comm (Nat.gcdB n g),
      ← Nat.gcd_eq_gcd_ab, Nat.Coprime.gcd_eq_one hn, Nat.cast_one, one_smul]
  rw [key]
  exact add_mem (zsmul_mem hn' _) (zsmul_mem hg _)
