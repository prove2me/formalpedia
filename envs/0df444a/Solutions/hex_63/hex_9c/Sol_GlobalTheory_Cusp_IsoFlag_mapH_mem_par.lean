-- Prove2me | solution 1 for GlobalTheory.Cusp.IsoFlag.mapH_mem_par
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T03:00:19.064128+00:00
-- url     : https://prove2.me/submissions/ba7fe384-329e-4416-b22b-43931a5172a4

import Mathlib
import Definitions.hex_e4.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsCuspFunIffConstTerm
import Definitions.hex_9d.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HermitianSpaceBaseLatticeEqFrameLattice
import Definitions.hex_dd.hex_96.Def_Development_AbelianVarietyTheory_Definitions_Foundations_WittIndexEqZeroIff
import Theorems.hex_a2.hex_08.Thm_GlobalTheory_Cusp_mapH_mem_parab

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
open GlobalTheory.Cusp.IsoFlag
variable {V : HSpace E} (𝔉 : IsoFlag V)
variable (hc : CMData F E) (R : Type) [CommRing R] [Algebra F R]
variable {𝔉 hc R} {g : HA R hc.sig V.gram}
variable (𝔉 hc R)
variable {W : Submodule E V.V} (hW : IsIsotropic V W)
variable {𝔉 hc R} {R' : Type} [CommRing R'] [Algebra F R']
namespace GlobalTheory.Cusp.IsoFlag
theorem _root_.solution (φ : R →ₐ[F] R') (hg : g ∈ 𝔉.par hc R) : mapH hc.sig V.gram φ g ∈ 𝔉.par hc R' :=
  mem_par.2 fun i => mapH_mem_parab φ (mem_par.1 hg i)
end GlobalTheory.Cusp.IsoFlag
