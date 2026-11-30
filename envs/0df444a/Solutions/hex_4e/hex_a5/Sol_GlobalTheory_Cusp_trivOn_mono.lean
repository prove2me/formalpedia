-- Prove2me | solution 1 for GlobalTheory.Cusp.trivOn_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T02:21:29.190445+00:00
-- url     : https://prove2.me/submissions/a272c2ca-2a2d-4401-b6ee-003b01d5e1b5

import Mathlib
import Definitions.hex_e4.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsCuspFunIffConstTerm
import Definitions.hex_9d.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HermitianSpaceBaseLatticeEqFrameLattice
import Definitions.hex_dd.hex_96.Def_Development_AbelianVarietyTheory_Definitions_Foundations_WittIndexEqZeroIff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Cusp
open scoped TensorProduct
open NumberField IsDedekindDomain Matrix
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions Formalism.UG GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups GlobalTheory.AutFunCompare
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
variable (hc : CMData F E) (V : HSpace E) (R : Type) [CommRing R] [Algebra F R]
variable {hc V R} {A B W : Submodule E V.V} {g : HA R hc.sig V.gram}
namespace GlobalTheory.Cusp
theorem _root_.solution {A' B' : Submodule E V.V} (h1 : A ≤ A') (h2 : A' ≤ B') (h3 : B' ≤ B) :
    trivOn hc V R A B ≤ trivOn hc V R A' B' := fun _ hg =>
  (mem_trivOn_iff_maps h2).2 fun y hy => extSub_mono V R h1 (hg.2 y (extSub_mono V R h3 hy))
end GlobalTheory.Cusp
