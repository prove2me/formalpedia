-- Prove2me | solution 1 for GlobalTheory.HeightCounting.OverSet.subset
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-05T22:24:05.042049+00:00
-- url     : https://prove2.me/submissions/346a5000-2e7a-4453-bf29-a4d7fc7836e4

import Mathlib
import Definitions.hex_dd.hex_c2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NonemptyAllIff
import Definitions.hex_86.hex_f5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StableIffCarrierEq
import Definitions.hex_e7.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsIsScalar
import Definitions.hex_3f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotTeichTrivOfIsDelta
import Definitions.hex_bf.hex_f9.Def_Formalism_LocalToGlobal_IndefiniteReal_DoubleCosetOperators_NHkRow
import Definitions.hex_80.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SubsetTwistExceptionalPlaces

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HeightCounting
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2 Formalism.L2.Host Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev
  Formalism.IndefR.Mult Formalism.IndefR.RecTie Formalism.IndefR.NX Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP NumberField IsDedekindDomain GlobalTheory.Mem
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 400000
namespace GlobalTheory.HeightCounting
namespace OverSet
theorem _root_.solution {D : D7} {S S' : Finset (PlE D.host)} {s : Finset ℕ} (h : OverSet D S s)
    (hs : ∀ p ∈ s, placesOver D.host.E p ⊆ ↑S') : S ⊆ S' :=
  fun P hP => (h P hP).elim fun p hp => hs p hp.1 hp.2
end OverSet
end GlobalTheory.HeightCounting
