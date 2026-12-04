-- Prove2me | solution 1 for GlobalTheory.OffPartLattice.isFrame_moved
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T15:03:51.631421+00:00
-- url     : https://prove2.me/submissions/0ba3602b-5ad3-4306-bec8-6dfc5ab593a8

import Mathlib
import Definitions.hex_37.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SmulMtCutPartCompl
import Definitions.hex_30.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemLatticeStabilizerOfLocalIntegralInBasis
import Definitions.hex_48.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MemLatOIffExistsActO
import Definitions.hex_68.hex_28.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LatSelfDualOfUnimod
import Definitions.hex_b5.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OffPlacesPartMovedLevelKeepsStandardHomLattice
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.ExpansionInvariance
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
noncomputable section
open GlobalTheory GlobalTheory.OffPartLattice
open GlobalTheory.StdFrames Matrix
variable {D : D7}
namespace GlobalTheory.OffPartLattice
theorem _root_.solution {n : ℕ} (Λ₀ Λ : Submodule (𝓞 D.host.E) (Fin n → D.host.E)) (β Uf : GL (Fin n) (Lev.EAf D))
    (hβ : IsFrame β Λ) (hU : ∀ v, v ∈ Formalism.L2.Herm.hatL (F := D.host.F) Λ₀ ↔ Uf.val *ᵥ v ∈ Formalism.L2.Herm.hatL (F := D.host.F) Λ) :
    IsFrame (Uf⁻¹ * β) Λ₀ := by
  intro x
  rw [hU, hβ]
  have e : ((Uf⁻¹ * β)⁻¹ : GL (Fin n) (Lev.EAf D)).val = (β⁻¹ : GL (Fin n) (Lev.EAf D)).val * Uf.val := by
    rw [_root_.mul_inv_rev, inv_inv, Units.val_mul]
  rw [e, ← Matrix.mulVec_mulVec]
end GlobalTheory.OffPartLattice
