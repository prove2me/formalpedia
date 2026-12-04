-- Prove2me | solution 1 for GlobalTheory.Mem.R3.DTheta.isIo_transfer
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T10:27:44.192488+00:00
-- url     : https://prove2.me/submissions/00f2e186-5ab5-4df1-a88e-9cb5b0df5681

import Mathlib
import Definitions.hex_86.hex_f5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StableIffCarrierEq
import Definitions.hex_dc.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GoodProjectorSmallestSpaceForms
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_b6.hex_1f.Thm_Formalism_IndefR_FWT_IsChosenExtremalVector_io
import Theorems.hex_2a.hex_a7.Thm_Formalism_IndefR_FWT_KapIs_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.RecTie Formalism.IndefR.Lev Formalism.L2.Rows GlobalTheory.Mem GlobalTheory.Mem.R3
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.DTheta
namespace GlobalTheory.Mem.R3.DTheta
theorem _root_.solution {G H S Sinf Ds Dt : Type*} [MeasurableSpace H] [AddCommGroup Sinf] [Module ℂ Sinf]
    [AddCommGroup Ds] [Module ℂ Ds] [AddCommGroup Dt] [Module ℂ Dt] {ν : Measure H} {𝓕 : Set H}
    {th : G → H → S → ℂ} {pt : Sinf → S} {T : Sinf →ₗ[ℂ] Ds →ₗ[ℂ] Dt} {CCs CCs' : Submodule ℂ (Ds →ₗ[ℂ] (H → ℂ))}
    {CCt CCt' : Submodule ℂ (Dt →ₗ[ℂ] (G → ℂ))} {io : CCs →ₗ[ℂ] CCt} {io' : CCs' →ₗ[ℂ] CCt'}
    (h : Lift.IsIo ν 𝓕 th pt T CCs CCt io) (hc : ∀ F : CCs', ∃ F' : CCs, F.1 = F'.1 ∧ (io' F).1 = (io F').1) :
    Lift.IsIo ν 𝓕 th pt T CCs' CCt' io' where
  integ F φ v g := by
    obtain ⟨F', h1, -⟩ := hc F
    rw [h1]
    exact h.integ F' φ v g
  eq F φ v g := by
    obtain ⟨F', h1, h2⟩ := hc F
    rw [h1, h2]
    exact h.eq F' φ v g
end GlobalTheory.Mem.R3.DTheta
