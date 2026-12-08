-- Prove2me | solution 1 for P2M_GlobalTheory_LocBesChar_psiE___f69c16891334
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-08T00:01:32.918674+00:00
-- url     : https://prove2.me/submissions/35ce7c46-e7b9-4934-bf07-806af14b0be5

import Mathlib
import Definitions.hex_2f.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ExistsUnitarySupportedAtPlaceOfMulEqIdem
import Definitions.hex_fb.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PlacesToAdeles
import Definitions.hex_e6.hex_6b.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsHermitianAuxiliaryVectorSystemBesselVectors
import Definitions.hex_ff.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BesselCharacterLocalElementEqSimpleEntrySum
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_68.hex_a6.Thm_GlobalTheory_LocMod_Witness_xi_ne
import Theorems.hex_04.hex_84.Thm_P2M_GlobalTheory_LocMod_Witness_e___89d131067e11
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory Matrix ValuativeRel GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.LocMod
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LocBesChar
open GlobalTheory.LocFrame (hA hQ besselAuxiliaryVectors IsHermitianAuxiliaryVectorSystem ent colN)
open Finset (range)
variable {D : D7} {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (p : Place D k)
namespace GlobalTheory.LocBesChar
theorem _root_.solution {ψ : AddChar (AF D.host.F) ℂ} {ψk : AddChar k Circle} (h : p.IsChar ψ ψk) (y : k) :
    psiE ψ (p.ι y) = ψk (y / p.xi) := by
  rw [h]
  congr 1
  have : p.ι y = p.ι (p.π (incA D D.host.xi0 * p.ι (y / p.xi))) := by
    rw [RingHom.map_mul, p.π_ι]
    change _ = p.ι (p.xi * _)
    rw [mul_div_cancel₀ _ (Witness.xi_ne p)]
  rw [this, p.ι_π, mul_left_comm, Witness.e_ι]
end GlobalTheory.LocBesChar
