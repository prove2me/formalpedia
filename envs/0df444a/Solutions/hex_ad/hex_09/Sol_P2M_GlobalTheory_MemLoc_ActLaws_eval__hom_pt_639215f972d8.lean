-- Prove2me | solution 1 for P2M_GlobalTheory_MemLoc_ActLaws_eval__hom_pt_639215f972d8
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T08:35:29.053811+00:00
-- url     : https://prove2.me/submissions/88cc71ac-33ec-413b-88e1-592c3dacfb86

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_4e.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsCrisP
import Definitions.hex_dc.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PadicIntHomUnique
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_4e.hex_4f.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrisMaps
import Definitions.hex_65.hex_fa.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrisMapsLoc
import Definitions.hex_09.hex_e9.Def_Development_AbelianVarietyTheory_CrystallinePeriods_AdicMaps
import Definitions.hex_b3.hex_24.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrisLoc
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_a3.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PeriodRingsGaloisActionLawsFrobeniusComm
import Theorems.hex_b8.hex_21.Thm_P2M_GlobalTheory_MemLoc_ActLaws_mem_map_of_eval__eq_zero_pt_27d3fe8c09e7
import Theorems.hex_23.hex_ab.Thm_P2M_GlobalTheory_MemLoc_ActLaws_eval__alg_pt_1f7045a4f16a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.MemLoc GlobalTheory.MemLoc.ActLaws
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.MemLoc
open scoped Formalism.Per
variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
namespace GlobalTheory.MemLoc.ActLaws
theorem _root_.solution (I : Ideal R) (hI : I.FG) (K : Ideal S) (f : R →+* S) (hf : I ≤ K.comap f)
    (φ : AdicCompletion I R →+* AdicCompletion K S)
    (hφ : ∀ r, φ (algebraMap R (AdicCompletion I R) r) = algebraMap S (AdicCompletion K S) (f r))
    (n : ℕ) (x : AdicCompletion I R) (y : R) (hy : AdicCompletion.evalₐ I n x = Ideal.Quotient.mk (I ^ n) y) :
    AdicCompletion.evalₐ K n (φ x) = Ideal.Quotient.mk (K ^ n) (f y) := by
  have h1 : x - algebraMap R (AdicCompletion I R) y ∈ (I ^ n).map (algebraMap R (AdicCompletion I R)) :=
    mem_map_of_evalₐ_eq_zero_pt I hI n _ (by rw [map_sub, hy, evalₐ_alg_pt, sub_self])
  have h2 : (I ^ n).map (algebraMap R (AdicCompletion I R)) ≤
      RingHom.ker ((AdicCompletion.evalₐ K n).toRingHom.comp φ) := by
    rw [Ideal.map_le_iff_le_comap]
    intro r hr
    have h3 : f r ∈ K ^ n := Ideal.le_comap_pow f n (Ideal.pow_right_mono hf n hr)
    rw [Ideal.mem_comap, RingHom.mem_ker, RingHom.comp_apply, hφ]
    exact (evalₐ_alg_pt K n (f r)).trans (Ideal.Quotient.eq_zero_iff_mem.2 h3)
  have h4 : AdicCompletion.evalₐ K n (φ (x - algebraMap R (AdicCompletion I R) y)) = 0 := h2 h1
  rw [map_sub, map_sub, hφ, evalₐ_alg_pt, sub_eq_zero] at h4
  exact h4
end GlobalTheory.MemLoc.ActLaws
