-- Prove2me | solution 1 for GlobalTheory.LocMod.TransLaw.zCol_zCol
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-08T00:01:59.976185+00:00
-- url     : https://prove2.me/submissions/26e81050-32aa-438d-aaea-6b0e929f190f

import Mathlib
import Definitions.hex_2f.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ExistsUnitarySupportedAtPlaceOfMulEqIdem
import Definitions.hex_fb.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PlacesToAdeles
import Definitions.hex_a7.hex_29.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CmHostImaginaryGeneratorNeZero
import Definitions.hex_75.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LocalFlatMapTranslationLawsJacobiToBesselFree
import Theorems.hex_7a.hex_8c.Thm_GlobalTheory_LocMod_TransLaw_zCol_gram

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory Matrix ValuativeRel
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.LocMod
open GlobalTheory GlobalTheory.LocMod GlobalTheory.LocMod.TransLaw
variable {D : D7} {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (p : Place D k)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {σ : ℕ} (B : BesLev D σ)
namespace GlobalTheory.LocMod.TransLaw
theorem _root_.solution : ((zCol B)ᴴ * B.V.gram * zCol B) 0 0 = star B.ζ ⬝ᵥ B.L.gram *ᵥ B.ζ := by
  rw [zCol_gram, zCol, ← Matrix.mul_assoc _ B.d.i₀, B.d.iso, ← Matrix.mul_assoc B.o.iBᴴ, ← Matrix.mul_assoc _ B.o.iB,
    B.o.isoB]
  rfl
end GlobalTheory.LocMod.TransLaw
