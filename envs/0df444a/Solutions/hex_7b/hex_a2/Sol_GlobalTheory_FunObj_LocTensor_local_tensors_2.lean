-- Prove2me | solution 2 for GlobalTheory.FunObj.LocTensor.local_tensors
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T00:31:28.234899+00:00
-- url     : https://prove2.me/submissions/7b92dca9-d851-423b-81f4-8116ad33d0c2

import Mathlib
import Definitions.hex_9b.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHasLocalSmall
import Definitions.hex_0f.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemMatLatSmulBlockLat
import Definitions.hex_88.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemGlLatCongOfSmul
import Definitions.hex_e9.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsNatDatumSquareFlip
import Theorems.hex_ad.hex_ea.Thm_GlobalTheory_FunObj_LocTensor_isNatDatum_flipAt
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_6e.hex_52.Thm_GlobalTheory_FunObj_LocTensor_exists_hasFlip_of_nat
import Theorems.hex_4c.hex_b0.Thm_GlobalTheory_FunObj_LocTensor_exists_hasLocal_big
import Theorems.hex_a2.hex_28.Thm_GlobalTheory_FunObj_LocTensor_exists_hasLocal_small
import Theorems.hex_7b.hex_4b.Thm_GlobalTheory_FunObj_LocTensor_exists_idemSum_locPl
import Theorems.hex_73.hex_bb.Thm_GlobalTheory_FunObj_RealMatch_exists_matched
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu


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
open GlobalTheory GlobalTheory.FunObj GlobalTheory.FunObj.LocTensor
open GlobalTheory.ChiGrid GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StdFrames Formalism.L2.DIV ValuativeRel
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} {G : GridData L sc} {μ₀ : T}
namespace GlobalTheory.FunObj.LocTensor
theorem _root_.solution (hL : L.Is μ₀) {W : G.Weil} (B : Frames G) (ρ : RealMatch W) (t : T) (i j : Fin D.R.m) :
    (∃ e, IsIdemSum e (locPl G t)) ∧
    (∀ e, IsIdemSum e (locPl G t) → ∀ (n : Pl D.host.E → ℕ) Φ, (∀ w ∈ locPl G t, IsNatDatum (unifAt w) (n w) (Φ w)) →
      ∃ τ : TotT G (routeSmall t i j),
        HasLocal B t e (X := (i, j + 1)) (M := (i, j)) (Y := (i + 1, j)) ⟨i.2.le, j.2⟩ ⟨i.2.le, j.2.le⟩ ⟨i.2, j.2.le⟩
          (IsLocVec W (.mu t i j) e (ρ.vT i j)) (IsLocVec W (.chi i j) e (ρ.vX i j)) τ Φ) ∧
    (∀ e, IsIdemSum e (locPl G t) → ∀ (n : Pl D.host.E → ℕ) Φ, (∀ w ∈ locPl G t, IsNatDatum (unifAt w) (n w) (Φ w)) →
      ∃ τ : TotT G (routeBig t i j),
        HasLocal B t e (X := (i, j + 1)) (M := (i + 1, j + 1)) (Y := (i + 1, j)) ⟨i.2.le, j.2⟩ ⟨i.2, j.2⟩ ⟨i.2, j.2.le⟩
          (IsLocVec W (.chi i (j + 1)) e (ρ.vX i (j + 1))) (IsLocVec W (.mu t (i + 1) j) e (ρ.vT (i + 1) j)) τ Φ) ∧
    ((∀ w ∈ locPl G t, ((D.host.QS * D.host.q * Ideal.absNorm D.host.ccK : ℕ) : 𝓞 D.host.E) ∉ w.asIdeal) →
      ∀ n Φ, (∀ w ∈ locPl G t, depthAt G w ≤ n w ∧ IsNatDatum (unifAt w) (n w) (Φ w)) →
        ∃ τ τ', HasFlip B t ρ i j n Φ τ τ' ∧ ∀ b, ∃ a, ρ.Matched a b ∧ IsMatched B t ρ i j (tensT W a τ) (tensT W b τ')) := by
  refine ⟨exists_idemSum_locPl hL G t, fun e he n Φ h => exists_hasLocal_small B ρ t i j hL he h,
    fun e he n Φ h => exists_hasLocal_big B ρ t i j hL he h, fun hb n Φ h => ?_⟩
  obtain ⟨τ, τ', H⟩ := exists_hasFlip_of_nat B ρ t i j hL (fun w hw => (h w hw).2)
    fun w hw => isNatDatum_flipAt hL W i j hw (hb w hw) (h w hw).1 (h w hw).2
  refine ⟨τ, τ', H, fun b => ?_⟩
  obtain ⟨a, ha⟩ := ρ.exists_matched i j b
  exact ⟨a, ha t, a, b, τ, τ', n, Φ, ha t, h, H, rfl, rfl⟩
end GlobalTheory.FunObj.LocTensor
