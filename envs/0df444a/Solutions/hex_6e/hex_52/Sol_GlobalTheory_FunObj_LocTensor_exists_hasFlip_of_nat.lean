-- Prove2me | solution 1 for GlobalTheory.FunObj.LocTensor.exists_hasFlip_of_nat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T13:28:48.280576+00:00
-- url     : https://prove2.me/submissions/43f29470-7e4a-4c05-b0ac-e922b8fdb102

import Mathlib
import Definitions.hex_3e.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsNotRelZero
import Definitions.hex_70.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuationLeOneOfMem
import Definitions.hex_b4.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnderMemAndPlaceAboveEqOfMem
import Definitions.hex_9b.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHasLocalSmall
import Theorems.hex_a2.hex_28.Thm_GlobalTheory_FunObj_LocTensor_exists_hasLocal_small
import Theorems.hex_4c.hex_b0.Thm_GlobalTheory_FunObj_LocTensor_exists_hasLocal_big
import Theorems.hex_7b.hex_4b.Thm_GlobalTheory_FunObj_LocTensor_exists_idemSum_locPl
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField MeasureTheory Matrix
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
open GlobalTheory GlobalTheory.FunObj GlobalTheory.FunObj.LocTensor
open GlobalTheory.ChiGrid GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StdFrames Formalism.L2.DIV ValuativeRel GlobalTheory.PlaceModel
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
variable {D : D7}
variable {S T : HSp D} {ΛS : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E)}
  {ΛT : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E)}
variable {T₀ : Type} {L : LevCh D T₀} {sc : Consts} {G : GridData L sc}
variable {W : G.Weil} (B : Frames G) (ρ : RealMatch W) (t : T₀) (i j : Fin D.R.m) {μ₀ : T₀}
namespace GlobalTheory.FunObj.LocTensor
theorem _root_.solution (hL : L.Is μ₀) {n : Pl D.host.E → ℕ}
    {Φ : ∀ w, Matrix (Fin ((locGrid G t w).rank (i, j))) ((locGrid G t w).Cols i j) (Kw w) → ℂ}
    (hΦ : ∀ w ∈ locPl G t, IsNatDatum (unifAt w) (n w) (Φ w))
    (hΦ' : ∀ w ∈ locPl G t, IsNatDatum (unifAt w) (n w) (flipAt W t i j w (n w) (Φ w))) :
    ∃ τ τ', HasFlip B t ρ i j n Φ τ τ' := by
  obtain ⟨e, he⟩ := exists_idemSum_locPl hL G t
  obtain ⟨τ', h'⟩ := exists_hasLocal_small B ρ t i j hL he hΦ
  obtain ⟨τ, h⟩ := exists_hasLocal_big B ρ t i j hL he hΦ'
  exact ⟨τ, τ', e, he, h', h⟩
end GlobalTheory.FunObj.LocTensor
