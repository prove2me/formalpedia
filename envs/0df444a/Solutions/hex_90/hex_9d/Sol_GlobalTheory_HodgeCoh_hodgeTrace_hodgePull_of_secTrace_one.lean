-- Prove2me | solution 1 for GlobalTheory.HodgeCoh.hodgeTrace_hodgePull_of_secTrace_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T16:39:12.168937+00:00
-- url     : https://prove2.me/submissions/3e66908c-4281-439b-ab08-ded7ae2f70f9

import Mathlib
import Definitions.hex_7d.hex_93.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_SurjectiveOfLocallySurjective
import Definitions.hex_a5.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSecImageNonzeroLocus
import Definitions.hex_72.hex_44.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_OmegaPullId
import Definitions.hex_bf.hex_49.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_OmegaPullOmegaTraceOfSecTraceOne
import Theorems.hex_27.hex_20.Thm_GlobalTheory_HodgeCoh_omegaPull_omegaTrace_of_secTrace_one
import Theorems.hex_67.hex_1f.Thm_GlobalTheory_CechDR_IsPull1_zero
import Theorems.hex_1a.hex_79.Thm_GlobalTheory_CechDR_IsPull2_zero
import Theorems.hex_87.hex_8b.Thm_GlobalTheory_SheafLES_map_add_hom
import Theorems.hex_19.hex_66.Thm_GlobalTheory_SheafLES_map_id
import Theorems.hex_f3.hex_c1.Thm_GlobalTheory_SheafLES_map_zero_hom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.SheafLES.map_id
attribute [local simp] GlobalTheory.SheafLES.map_zero_hom



set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace ReciprocityTheory.ChartRestriction.G.Geo.Tor
noncomputable section
open GlobalTheory GlobalTheory.HodgeCoh
open GlobalTheory.CechDR
variable {k : Type} [CommRing k] {X X' : Scheme.{0}} {s : X ⟶ Sp k} {s' : X' ⟶ Sp k}
  {f : X' ⟶ X} [IsFinite f] [Etale f]
namespace GlobalTheory.HodgeCoh
theorem _root_.solution (hf : f ≫ s = s') (j q d : ℕ)
    (hd : ∀ (U : X.Opens) (hU : IsAffineOpen U), secTrace (f := f) s s' hU 1 = d) (x : hodgeH s j q) :
    hodgeTrace hf j q (hodgePull hf j q x) = d • x := by
  letI := algΓ s
  have hmap : ∀ n : ℕ, cohOn.map k (n • 𝟙 (Omega s j)) ⊤ q = n • LinearMap.id := fun n ↦ by
    induction n with
    | zero => rw [zero_smul, zero_smul]; exact cohOn.map_zero_hom k _ _ ⊤ q
    | succ n ih => rw [succ_nsmul, succ_nsmul, cohOn.map_add_hom, ih, cohOn.map_id]
  rw [hodgeTrace_hodgePull, omegaPull_omegaTrace_of_secTrace_one hf j d hd, hmap]
  rfl
end GlobalTheory.HodgeCoh
