-- Prove2me | solution 1 for GlobalTheory.FinPl.Model.isLat_std
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-08T00:01:51.318654+00:00
-- url     : https://prove2.me/submissions/8686e6a6-1389-4bfd-8586-f193b159e366

import Mathlib
import Definitions.hex_e7.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsSumFrame
import Definitions.hex_49.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EqPlaceIdemOfIsPrimeIdem
import Definitions.hex_00.hex_81.Def_Development_AbelianVarietyTheory_Definitions_Foundations_GLintEqKOAndPrincEqKOne
import Definitions.hex_35.hex_87.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsInertPlOfInertOff
import Definitions.hex_1b.hex_38.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SingleMemIdAt
import Theorems.hex_df.hex_56.Thm_GlobalTheory_FinPl_Model_single_mem_idAt
import Theorems.hex_49.hex_cd.Thm_GlobalTheory_FinPl_Model_mem_latV_std

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.LatPair GlobalTheory.SplitWeil ValuativeRel IsLocalRing
open scoped TensorProduct Pointwise
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FinPl GlobalTheory.FinPl.Model
open GlobalTheory.AdelicU GlobalTheory.AdelicU.Supp
variable {D : D7}
attribute [local instance] GlobalTheory.FinPl.Model.relAt
attribute [local instance] GlobalTheory.FinPl.Model.locAt
namespace GlobalTheory.FinPl.Model
theorem _root_.solution {v : Pl D} (τ : D.host.E →ₐ[D.host.F] Fv D.host.F v) (S : HSp D) (L : Lat S)
    (hL : ∀ x, x ∈ L ↔ ∀ i, ∃ b : 𝓞 D.host.E, (b : D.host.E) = x i) :
    (frame τ S 1).IsLat L (Submodule.pi Set.univ fun _ => (1 : Submodule 𝒪[Fv D.host.F v] (Fv D.host.F v))) := fun x => by
  rw [mem_latV_std S L hL, Submodule.mem_pi]
  refine forall_congr' fun i => ?_
  have e : ((frame τ S 1).b *ᵥ x) = x := Matrix.one_mulVec x
  rw [e]
  have h1 : (splitPt τ).sec (x i) ∈ idAt D (· = v) := Ideal.mul_mem_right _ _ (single_mem_idAt v _)
  rw [show (splitPt τ).sec (x i) ∈ intAt D (· = (splitPt τ).v) ↔ _ from and_iff_right h1, ← (splitPt τ).int_iff,
    Submodule.mem_one]
  exact ⟨fun h => let ⟨b, hb⟩ := h trivial; hb ▸ b.2, fun h _ => ⟨⟨_, h⟩, rfl⟩⟩
end GlobalTheory.FinPl.Model
