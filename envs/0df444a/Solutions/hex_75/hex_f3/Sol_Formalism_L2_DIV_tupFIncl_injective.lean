-- Prove2me | solution 1 for Formalism.L2.DIV.tupFIncl_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T12:16:24.185774+00:00
-- url     : https://prove2.me/submissions/611ac63f-df27-4884-8e25-38f5e07815ba

import Definitions.hex_41.hex_8f.Def_Formalism_LocalToGlobal_IndefiniteReal_ZeroPartEigenvalueConvention
import Definitions.hex_a1.hex_ff.Def_Formalism_LocalToGlobal_Divisibility_HeckeCSDICommTrRep
import Definitions.hex_22.hex_d6.Def_Formalism_LocalToGlobal_Divisibility_ColumnFamilyPlaceCharacterComap
import Definitions.hex_18.hex_03.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksComap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Polynomial
open scoped TensorProduct InnerProductSpace
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.DivisionValues Formalism.L2.Indef
variable {X : Col.Fields} {Pr : Col.Primes X} {R : Ranks} (W : Col.Wts X Pr.Word R) (Ch : Col.Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ} (hX : X.Ok)
namespace Formalism.L2.DIV
theorem _root_.solution {TU TU' : Finset (Tup X.F X.E X.K S)} (hs : TU ⊆ TU') : Function.Injective (tupFIncl hs) := by
  intro a b h
  obtain ⟨a, ha⟩ := a
  obtain ⟨b, hb⟩ := b
  have h1 : a = b := congrArg Subtype.val h
  subst h1
  rfl
end Formalism.L2.DIV
