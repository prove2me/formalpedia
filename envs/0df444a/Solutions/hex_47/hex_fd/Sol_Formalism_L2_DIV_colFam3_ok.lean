-- Prove2me | solution 1 for Formalism.L2.DIV.colFam3_ok
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T20:28:17.97887+00:00
-- url     : https://prove2.me/submissions/fa58ee34-3454-4e59-89e3-220b1f866b7a

import Mathlib
import Definitions.hex_11.hex_9a.Def_Formalism_LocalToGlobal_Divisibility_TrivialExtensionSideWellFormed
import Definitions.hex_9a.hex_5b.Def_Formalism_LocalToGlobal_Divisibility_DivisionHeightBoundColumns
import Definitions.hex_72.hex_ce.Def_Formalism_LocalToGlobal_Columns_HeckeInert
import Definitions.hex_7a.hex_64.Def_Formalism_LocalToGlobal_Columns_HeckeInertLemmas
import Definitions.hex_ec.hex_01.Def_Formalism_LocalToGlobal_Columns_HeckeInertTr
import Definitions.hex_a1.hex_ff.Def_Formalism_LocalToGlobal_Divisibility_HeckeCSDICommTrRep
import Theorems.hex_70.hex_63.Thm_Formalism_L2_DIV_colFam_ok
import Theorems.hex_10.hex_cd.Thm_Formalism_L2_DIV_heckeCSDAll_comm
import Theorems.hex_99.hex_35.Thm_Formalism_L2_DIV_heckeCSDI_comm_trRep
import Theorems.hex_f3.hex_a5.Thm_Formalism_L2_DIV_heckeCSDI_split
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.DivisionValues Formalism.L2.Indef
variable {X : Col.Fields} {Pr : Col.Primes X} {R : Ranks} (W : Col.Wts X Pr.Word R) (Ch : Col.Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ} (hX : X.Ok)
variable (v0 : InfinitePlace X.K) (TU : Finset (Tup X.F X.E X.K S))
  (Xg : Finset (Col.G0 X.E Pr.vGs R.r → X.K)) (S0 : Set (HeightOneSpectrum (𝓞 X.E)))
  (xiVal : Tup X.F X.E X.K S → HeightOneSpectrum (𝓞 X.E) → X.Kˣ)
  (trIv : Fin R.m → (Col.LevOffI ∅ Pr.vGs S0 × List ℕ → X.K) → Col.LevOffI ∅ Pr.vGs S0 × List ℕ → X.K)
theorem solution (hH : ColHyp3 W Ch sel v0 TU Xg S0) : (colFam3 W Ch sel hX v0 TU Xg S0 xiVal trIv).Ok3 1 where
  ok2 := colFam_ok W Ch sel hX v0 TU Xg S0 xiVal hH.base
  what₂ τ :=
    { comm := heckeCSDAll_comm _ _ _ _ _ (hH.commAllR τ)
      split := heckeCSDI_split _ _ _ _ _ (hH.splitIR τ)
      opG := fun k g => heckeCSDI_comm_trRep _ _ _ _ _ _ _ k g
      plI_inj := Subtype.val_injective }
  lifts j τ :=
    { comm := heckeCSDAll_comm _ _ _ _ _ (hH.commAllL j τ)
      split := heckeCSDI_split _ _ _ _ _ (hH.splitIL j τ)
      opG := fun k g => heckeCSDI_comm_trRep _ _ _ _ _ _ _ k g
      plI_inj := Subtype.val_injective }
