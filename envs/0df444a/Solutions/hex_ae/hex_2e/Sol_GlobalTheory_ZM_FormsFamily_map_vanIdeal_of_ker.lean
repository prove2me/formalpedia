-- Prove2me | solution 1 for GlobalTheory.ZM.FormsFamily.map_vanIdeal_of_ker
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T07:51:35.755914+00:00
-- url     : https://prove2.me/submissions/d9463635-de41-4fdd-abdc-8d596f3cc1c2

import Mathlib
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_a7.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ProjectiveCokerOfIsLocallyConstantFinrankRange
import Definitions.hex_de.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_EvalEqZeroOfMemVanIdeal
import Theorems.hex_21.hex_23.Thm_GlobalTheory_ZM_FormsFamily_map_cmp_formsIn
import Theorems.hex_82.hex_e6.Thm_GlobalTheory_ZM_FormsFamily_component_mem_vanIdeal
import Theorems.hex_89.hex_0a.Thm_GlobalTheory_ZM_FormsFamily_ker_ev
import Theorems.hex_c2.hex_a5.Thm_GlobalTheory_ZM_FormsFamily_map_cmp_ker_ev

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Module
open Function (Injective)
open scoped TensorProduct
open GlobalTheory.ZM
noncomputable section
open GlobalTheory GlobalTheory.ZM GlobalTheory.ZM.FormsFamily
variable {R σ Hh : Type} [CommRing R]
namespace GlobalTheory.ZM.FormsFamily
theorem _root_.solution [Finite Hh] (B : Type) [CommRing B] [Algebra R B] (d : ℕ) (p : Hh → σ → R)
    (h : (LinearMap.ker (ev d p)).baseChange B = LinearMap.ker ((ev d p).baseChange B)) :
    (vanIdeal d p).map (map (algebraMap R B)) = vanIdeal d fun h i => algebraMap R B (p h i) := by
  have h1 := map_cmp_ker_ev B d p
  rw [← h, ker_ev, map_cmp_formsIn B _ (component_mem_vanIdeal d p)] at h1
  apply le_antisymm
  · rw [vanIdeal, Ideal.map_span, Ideal.span_le]
    rintro _ ⟨F, hF, rfl⟩
    exact (h1.le ⟨IsHomogeneous.map hF.1 _, Ideal.mem_map_of_mem _ (Ideal.subset_span hF)⟩).2
  · rw [vanIdeal, Ideal.span_le]
    intro F hF
    exact (h1.ge ⟨hF.1, Ideal.subset_span hF⟩).2
end GlobalTheory.ZM.FormsFamily
