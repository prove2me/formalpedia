-- Prove2me | solution 1 for Formalism.IndefR.Fock.IoExist.realKVCompatU_of_hw
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T13:15:51.692912+00:00
-- url     : https://prove2.me/submissions/02935739-463d-4183-8e59-fb6dcd9f2dcb

import Definitions.hex_bc.hex_e2.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_RealKVCompatU
import Definitions.hex_1f.hex_45.Def_Formalism_LocalToGlobal_IndefiniteReal_FockModel2
import Definitions.hex_89.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_ContinuousSplitInv
import Definitions.hex_3f.hex_c4.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_IoExist
import Theorems.hex_68.hex_41.Thm_Formalism_IndefR_Fock_IoExist_ioPiExists_of
import Theorems.hex_57.hex_c3.Thm_Formalism_IndefR_Fock_IoExist_realKVCompatU_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Mult Formalism.IndefR.Links
  Formalism.IndefR.WeilFull Formalism.IndefR.Fock.Exist Matrix
open scoped ComplexOrder
open Formalism Formalism.IndefR Formalism.IndefR.Fock Formalism.IndefR.Fock.IoExist
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {V W : HSp D} {S' : D.what₂.Tau → SPar}
namespace Formalism.IndefR.Fock.IoExist
theorem _root_.solution (hFE : FockEquivOfReal D) (hHW : IoPiFromHW D) (hLine : LineAtExists D)
    {ψ : AddChar (AF D.host.F) ℂ} {θ : InfFam D} {αV αW : D.what₂.Tau → ℚ} (M : DSModel W S') (c : CoefA V)
    (BV : D.what₂.Tau → Matrix (Fin V.rank) (Fin V.rank) ℂ) (p : D.what₂.Tau → ℕ) (a : ℤ) (e : D.what₂.Tau → ℤ)
    (ap am : D.what₂.Tau → ℕ → ℕ) (Δ : PolF D W.rank V.rank)
    (hψ : IsStdChar D ψ (-1)) (hθ : IsInfFam θ) (hV : ∀ τ, (gramAt D V τ).PosDef) (ha : 2 * a = (V.rank : ℤ))
    (hW : Odd W.rank) (hBV : ∀ τ, (BV τ)ᴴ * gramAt D V τ * BV τ = 1) (hc : c.Is)
    (hαV : ∀ τ, αV τ = -(e τ : ℚ)) (hαW : ∀ τ, αW τ = -(e τ : ℚ) - 1 / 2)
    (hM : ∀ τ, (∀ i, M.ε τ i = decide ((i : ℕ) < p τ)) ∧
      KVWeightAt W.rank (p τ) V.rank (αV τ) (ap τ) (am τ) (Formalism.QuantumDeterminants.lowK (M.ε τ) (M.lam τ)))
    (hcw : CoefLowWt θ V BV c (nuDelta V.rank W.rank p e ap am))
    (hΔ : Δ = delta p (fun τ => W.rank - p τ) ap am) :
    RealKVCompatU ψ θ V W αV αW M c BV Δ :=
  realKVCompatU_of hFE (ioPiExists_of hHW) hLine M c BV p a e ap am Δ hψ hθ hV ha hW hBV hc hαV hαW hM hcw hΔ
end Formalism.IndefR.Fock.IoExist
