-- Prove2me | solution 1 for GlobalTheory.TwInputs.SideBLoc.exists_sideB_withLoc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:58:30.374307+00:00
-- url     : https://prove2.me/submissions/953a301e-e940-42aa-b557-fe86ecacc78c

import Mathlib
import Definitions.hex_38.hex_00.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnivChar
import Definitions.hex_86.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NoFormsOff
import Definitions.hex_fc.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SideMultiplicityCharacter
import Definitions.hex_98.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TwistSecondStepKeptWithLocalisations
import Theorems.hex_3d.hex_98.Thm_Formalism_HN_satR
import Theorems.hex_e6.hex_f1.Thm_GlobalTheory_HeightCounting_FitTw_chiL
import Theorems.hex_0d.hex_a4.Thm_GlobalTheory_HeightCounting_FitTw_deltaReadL
import Theorems.hex_3c.hex_42.Thm_GlobalTheory_HeightCounting_FitTw_twTiedL


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2 Formalism.L2.Host Formalism.L2.DIV Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.NX GlobalTheory.HeightCounting GlobalTheory.TwInputs GlobalTheory.SeriesTie NumberField IsDedekindDomain Polynomial
open Formalism.MainNotions.IntegralHeckeForms (TwOK ClsQ HkIdx V0 Fm0)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.HeightCounting.FitTw
noncomputable section
open GlobalTheory GlobalTheory.TwInputs GlobalTheory.TwInputs.SideBLoc
set_option maxHeartbeats 8000000
namespace GlobalTheory.TwInputs.SideBLoc
theorem _root_.solution : ∀ (D : D7) (cf : CharFrame D) (Rw : RowSide D) (low : Finset ℕ) (Pq : HeightOneSpectrum (𝓞 (maximalRealSubfield D.host.E)) → PlE D.host) (S : RatDat D.ntw) (hL : ∀ j, ℕ → PlE D.host → Module.End D.what₂.LL (S.WL j)) (eig : ℕ → D.what₂.FT → ℕ → PlE D.host → ↥D.LL0) (θ : ∀ kk : Fin 2, Multiplicative (ZMod (D.host.g kk)) →* (↥D.LL0)ˣ) (Bs : SideB D cf Rw low Pq S hL eig θ), ∀ (L : LocAll (lay0 D)) (ψ : (withLoc L).nd.Loc → NC.HC D.host.E), (∀ a, NC.ReadC (withLoc L).nd.plOm.1 ((withLoc L).ntw.psiL a) (NC.iotaC (withLoc L) a) (ψ a) 0) → ∃ Rw' : RowSide (withLoc L), HEq Rw'.locR Rw.locR ∧ ∃ Bs' : SideB (withLoc L) (cfL L cf) Rw' low Pq ({ S with } : RatDat (withLoc L).ntw) hL eig θ, HEq Bs'.rowS Bs.rowS := by
  intro D cf Rw low Pq S hL eig θ Bs L ψ hψ
  refine ⟨⟨Rw.locR, Rw.satR, Rw.lab_eq⟩, HEq.rfl, ?_⟩
  exact ⟨{ Bs with
    twF := twFL L Bs.twF
    tw := twTiedL L Bs.tw
    chiD := chiDL L Bs.chiD ψ
    chi := chiL L Bs.chi ψ hψ
    deltaRead := deltaReadL L Bs.deltaRead
    exp := expL L Bs.exp }, HEq.rfl⟩
end GlobalTheory.TwInputs.SideBLoc
