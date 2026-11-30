-- Prove2me | solution 1 for GlobalTheory.Cusp.IsoFlag.diagH_mem_unip
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T03:00:18.151425+00:00
-- url     : https://prove2.me/submissions/f9e88942-3e9f-4ce4-809f-6d4e87313f7e

import Mathlib
import Definitions.hex_e4.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsCuspFunIffConstTerm
import Definitions.hex_9d.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HermitianSpaceBaseLatticeEqFrameLattice
import Definitions.hex_dd.hex_96.Def_Development_AbelianVarietyTheory_Definitions_Foundations_WittIndexEqZeroIff
import Theorems.hex_c4.hex_75.Thm_GlobalTheory_Cusp_diagH_mem_trivOn
import Theorems.hex_c8.hex_d5.Thm_GlobalTheory_Cusp_IsoFlag_mem_unipRat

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
theorem _root_.solution [Nontrivial R] {γ : GRat hc V} : diagH hc.sig V.gram R γ ∈ 𝔉.unip hc R ↔ γ ∈ 𝔉.unipRat hc :=
  (mem_unip.trans (and_congr (forall_congr' fun i => diagH_mem_trivOn R (𝔉.le_succ i))
    (diagH_mem_trivOn R 𝔉.iso))).trans mem_unipRat.symm
end GlobalTheory.Cusp.IsoFlag
