-- Prove2me | solution 1 for GlobalTheory.NormUnitInert.Arith.goal_of_top
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:18:48.684295+00:00
-- url     : https://prove2.me/submissions/43bd4d45-03be-414c-b1af-5409fc090f08

import Mathlib
import Definitions.hex_31.hex_31.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_SameOffRefl
import Definitions.hex_24.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NatCastMemOfPlace
import Definitions.hex_97.hex_22.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_NormNatCoprime
import Definitions.hex_b4.hex_02.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_EqOfLeOfAbsNormEq
import Definitions.hex_b6.hex_7d.Def_Formalism_LocalRingCardinality_ConjSqrtMinusD
import Definitions.hex_22.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NormProdCmEmbeddingsEqOneOfInert
import Theorems.hex_46.hex_3f.Thm_GlobalTheory_NormUnitInert_Arith_coe_le_one
import Theorems.hex_fd.hex_7b.Thm_GlobalTheory_NormUnitInert_Arith_coprime_absNorm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsLocalization
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.NormUnitInert GlobalTheory.NormUnitInert.Arith
variable {K : Type*} [Field K] [NumberField K]
variable (c : K ≃+* K) (p : ℕ) [hp : Fact p.Prime] (𝔞 𝔟 : Submodule (𝓞 K) K)
variable {c p 𝔞 𝔟}
theorem solution {I : Ideal (𝓞 K)} (hC : Cnd c 𝔞 I) (htop : I ⊔ Ideal.span {((p : ℕ) : 𝓞 K)} = ⊤) :
    Goal p 𝔞 := by
  refine ⟨Ideal.absNorm I, coprime_absNorm p hC.1 htop, fun x hx => ?_, ?_⟩
  · have hs : ((Ideal.absNorm I : ℕ) : K) ∈ coeSubmodule K I :=
      (mem_coeSubmodule _ _).2 ⟨_, Ideal.absNorm_mem I, map_natCast _ _⟩
    have h := Submodule.mul_mem_mul hs hx
    rw [hC.2] at h
    exact coe_le_one _ h
  · have hs : ((Ideal.absNorm I : ℕ) : 𝓞 K) ∈ I.map (RingOfIntegers.mapRingEquiv c) := by
      have := Ideal.mem_map_of_mem (RingOfIntegers.mapRingEquiv c) (Ideal.absNorm_mem I)
      rwa [map_natCast] at this
    have hs' : ((Ideal.absNorm I : ℕ) : K) ∈ coeSubmodule K (I.map (RingOfIntegers.mapRingEquiv c)) :=
      (mem_coeSubmodule _ _).2 ⟨_, hs, map_natCast _ _⟩
    rw [← hC.2] at hs'
    have hle : coeSubmodule K I * 𝔞 ≤ 𝔞 := by
      rw [Submodule.mul_le]
      intro m hm n hn
      obtain ⟨y, -, rfl⟩ := (mem_coeSubmodule _ _).1 hm
      rw [← Algebra.smul_def]
      exact 𝔞.smul_mem y hn
    exact hle hs'
