-- Prove2me | solution 2 for Formalism.L2.DIV.TupF.incl_mu0F
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T11:05:42.501576+00:00
-- url     : https://prove2.me/submissions/dfeeb278-e3dd-4eaf-bd50-fb615e1cba24

import Mathlib
import Definitions.hex_a1.hex_ff.Def_Formalism_LocalToGlobal_Divisibility_HeckeCSDICommTrRep
import Definitions.hex_22.hex_d6.Def_Formalism_LocalToGlobal_Divisibility_ColumnFamilyPlaceCharacterComap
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
theorem solution {TU TC : Finset (Tup X.F X.E X.K S)} (h : TU ⊆ TC) : TupF.incl h (mu0F TU) = mu0F TC := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
