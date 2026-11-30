-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Cusp.LocFrame.UnitAt.inv_le_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T11:13:28.999196+00:00
-- url     : https://prove2.me/submissions/170c3060-793e-434a-baa1-3208667b8a7d

import Mathlib
import Definitions.hex_2a.hex_d3.Def_Formalism_HermitianLattices_StatementLat
import Definitions.hex_b2.hex_ad.Def_Development_AutomorphicSpectrum_Definitions_SemilocalProjection_HidaSetting
import Definitions.hex_8c.hex_b9.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_ExistsIntSmulIsAdicIntegralInTensorBasis
import Definitions.hex_07.hex_11.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PlaceEqOneOfNotMem
import Theorems.hex_17.hex_b9.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_LocFrame_place_le_one_iff
import Theorems.hex_cb.hex_42.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_LocFrame_place_mul_le_one
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open NumberField Matrix IsDedekindDomain
namespace GlobalTheory.CompanionTheory.Ar.Cusp.LocFrame
section Index
variable {W : Type} [AddCommGroup W]
end Index
variable {L : Type} [Field L] [NumberField L]
variable {n : ℕ}
private theorem adj_le_lemma (v : FinitePlace L) {T : Matrix (Fin n) (Fin n) L} (h : ∀ i j, v (T i j) ≤ 1)
    (i j : Fin n) : v (T.adjugate i j) ≤ 1 := by
  let S := (v.maximalIdeal.valuation L).valuationSubring
  let T' : Matrix (Fin n) (Fin n) S := fun a b =>
    ⟨T a b, by rw [Valuation.mem_valuationSubring_iff, ← place_le_one_iff]; exact h a b⟩
  have key : T.adjugate i j = S.subtype (T'.adjugate i j) :=
    (congrFun (congrFun (RingHom.map_adjugate S.subtype T') i) j).symm
  rw [key, place_le_one_iff]
  exact (T'.adjugate i j).2
end GlobalTheory.CompanionTheory.Ar.Cusp.LocFrame
end

set_option autoImplicit false
open NumberField Matrix IsDedekindDomain
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.LocFrame
variable {L : Type} [Field L] [NumberField L]
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.Cusp.LocFrame
namespace UnitAt
theorem _root_.solution {v : FinitePlace L} {T : Matrix (Fin n) (Fin n) L} (h : UnitAt v T) (i j : Fin n) :
    v (T⁻¹ i j) ≤ 1 := by
  rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
  apply place_mul_le_one v _ (adj_le_lemma v h.1 i j)
  rw [FinitePlace.coe_apply, map_inv₀, ← FinitePlace.coe_apply, h.2, inv_one]
end UnitAt
end GlobalTheory.CompanionTheory.Ar.Cusp.LocFrame
