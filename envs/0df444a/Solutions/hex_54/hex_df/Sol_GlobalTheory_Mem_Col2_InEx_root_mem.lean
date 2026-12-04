-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.InEx.root_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T12:55:55.51282+00:00
-- url     : https://prove2.me/submissions/6be35fe6-320d-4a65-abe7-fe389d18360e

import Mathlib
import Definitions.hex_d9.hex_7d.Def_Formalism_LocalToGlobal_Columns_RowFormsSel
import Definitions.hex_ae.hex_29.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsHalfPtIff
import Definitions.hex_92.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CmQuadraticFormEqAlternatingForm
import Definitions.hex_bf.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TrueColumnChoicesHeckeCharReferenceEqOne
import Definitions.hex_6d.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_HermitianCodeWordWeilElementMemQuadraticField
import Definitions.hex_f9.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NcardPrimesOverOfStabilizer
import Definitions.hex_a2.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsGaloisGe
import Definitions.hex_c2.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsTwistOfIsDelta
import Definitions.hex_e8.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CmInverseHalfDifferentMulRelativeDifferent
import Definitions.hex_41.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCommonField
import Definitions.hex_13.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BaseFieldsPrimesOk
import Definitions.hex_09.hex_81.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NotMemVGsOfMemQE
import Definitions.hex_aa.hex_06.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIntMulMemInvHalfDifferent
import Definitions.hex_f4.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalAdditiveCharApply
import Definitions.hex_83.hex_53.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOfCongSet
import Definitions.hex_a8.hex_96.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ResCharConj
import Definitions.hex_c2.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsColumnInputAssembled

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.Host GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Top NumberField IsDedekindDomain GlobalTheory.Mem.Col2
open Formalism.L2.Col (IsSel QE rowSG qOf XiUnitAt)
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.InEx
namespace GlobalTheory.Mem.Col2.InEx
theorem _root_.solution {K : Type} [Field K] (σ : K →+* ℂ) {n : ℕ} (hn : n ≠ 0)
    (h : ∃ x, σ x = Complex.exp (2 * Real.pi * Complex.I / n)) {z : ℂ} (hz : z ^ n = 1) : ∃ y, σ y = z := by
  have : NeZero n := ⟨hn⟩
  obtain ⟨x, hx⟩ := h
  obtain ⟨i, -, hi⟩ := (Complex.isPrimitiveRoot_exp n hn).eq_pow_of_pow_eq_one hz
  exact ⟨x ^ i, by rw [map_pow, hx, hi]⟩
end GlobalTheory.Mem.Col2.InEx
