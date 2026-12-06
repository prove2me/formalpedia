-- Prove2me | solution 1 for Formalism.L2.DIV.colSide3_WF_restrict
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T20:41:37.792472+00:00
-- url     : https://prove2.me/submissions/10309bf3-427b-474b-943c-f58b183a30c1

import Mathlib
import Definitions.hex_a1.hex_ff.Def_Formalism_LocalToGlobal_Divisibility_HeckeCSDICommTrRep
import Definitions.hex_22.hex_d6.Def_Formalism_LocalToGlobal_Divisibility_ColumnFamilyPlaceCharacterComap
import Theorems.hex_e7.hex_e5.Thm_Formalism_L2_DIV_colFam3_trISep_restrict_iff
import Theorems.hex_d6.hex_7d.Thm_Formalism_L2_DIV_colHyp3_restrict
import Theorems.hex_ff.hex_15.Thm_Formalism_L2_DIV_colSide3_WF
import Theorems.hex_7c.hex_91.Thm_Formalism_L2_DIV_colSubRes3_inBlock
import Theorems.hex_a6.hex_88.Thm_Formalism_L2_DIV_colSubRes3_stable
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
open Module NumberField IsDedekindDomain Polynomial
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.DivisionValues Formalism.L2.Indef
variable {X : Col.Fields} {Pr : Col.Primes X} {R : Ranks} (W : Col.Wts X Pr.Word R) (Ch : Col.Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ} (hX : X.Ok)
variable (v0 : InfinitePlace X.K) {TU TC : Finset (Tup X.F X.E X.K S)} (h : TU ⊆ TC)
  (Xg : Finset (Col.G0 X.E Pr.vGs R.r → X.K)) (S0 : Set (HeightOneSpectrum (𝓞 X.E)))
  (xiVal : Tup X.F X.E X.K S → HeightOneSpectrum (𝓞 X.E) → X.Kˣ)
  (trIv : Fin R.m → (Col.LevOffI ∅ Pr.vGs S0 × List ℕ → X.K) → Col.LevOffI ∅ Pr.vGs S0 × List ℕ → X.K)
variable (Zs : DefSub (colFam3 W Ch sel hX v0 TC Xg S0 xiVal trIv).amb3)
theorem solution (hH : ColHyp3 W Ch sel v0 TC Xg S0)
    (hI : (colFam3 W Ch sel hX v0 TC Xg S0 xiVal trIv).TrISep) (P : Col.LevFam X.E X.K R.r Pr.vGs)
    (hst : Zs.Stable) (hin : Zs.InBlock) :
    (colSide3 W Ch sel hX v0 TU Xg S0 xiVal trIv P (colSubRes3 W Ch sel hX v0 h Xg S0 xiVal trIv Zs)).WF := by
  exact colSide3_WF W Ch sel hX v0 TU Xg S0 xiVal trIv (colHyp3_restrict (h := h) (hH := hH) ..)
    ((colFam3_trISep_restrict_iff W Ch sel hX v0 h Xg S0 xiVal trIv).mpr hI) P
    (colSubRes3 W Ch sel hX v0 h Xg S0 xiVal trIv Zs)
    (colSubRes3_stable (h := h) (Zs := Zs) (hst := hst) ..)
    (colSubRes3_inBlock (h := h) (Zs := Zs) (hin := hin) ..)
