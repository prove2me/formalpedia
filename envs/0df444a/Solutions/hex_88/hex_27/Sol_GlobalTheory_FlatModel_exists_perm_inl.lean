-- Prove2me | solution 1 for GlobalTheory.FlatModel.exists_perm_inl
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T20:21:43.258417+00:00
-- url     : https://prove2.me/submissions/8e9625a7-639a-420b-a067-bd66b828f809

import Mathlib
import Definitions.hex_ae.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapPairDetCovec
import Definitions.hex_9c.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PluckerMinorsProportionalStatement
import Definitions.hex_0f.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitMinorOfIntegralMatrixStatement
import Definitions.hex_17.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValueStatementHolds
import Theorems.hex_24.hex_a2.Thm_GlobalTheory_AdicCompl_isAdicComplete
import Theorems.hex_8b.hex_10.Thm_GlobalTheory_IndefiniteRowSideFullHecke_EpsilonPairingZeta_IsIntegers_isAdicComplete
import Theorems.hex_d5.hex_1f.Thm_GlobalTheory_PadicComplexHost_isAdicComplete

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
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open NumberField IsDedekindDomain
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct NNReal
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD
open Formalism.L2.Pj GlobalTheory.HTLat GlobalTheory.HTLat.OmegaRank GlobalTheory.AllWt GlobalTheory.FlatLine GlobalTheory.CompHt GlobalTheory.FlatCore GlobalTheory.LineNorm
attribute [local instance] Over.cartesianMonoidalCategory
attribute [local instance] algPadicInt algPadicField towerPadic factPadic GlobalTheory.PadicComplexHost.isAdicComplete
open GlobalTheory GlobalTheory.FlatModel
theorem _root_.solution {p q : ℕ} (f : Fin p → Fin p ⊕ Fin q) (hf : Function.Injective f) :
    ∃ π : Equiv.Perm (Fin p ⊕ Fin q), ∀ k, π (Sum.inl k) = f k := by
  classical
  let e : {x : Fin p ⊕ Fin q // x ∈ Set.range Sum.inl} ≃ {x // x ∈ Set.range f} :=
    (Equiv.ofInjective _ Sum.inl_injective).symm.trans (Equiv.ofInjective f hf)
  refine ⟨Equiv.extendSubtype e, fun k => ?_⟩
  rw [Equiv.extendSubtype_apply_of_mem e _ ⟨k, rfl⟩]
  simp [e]
