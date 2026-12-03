-- Prove2me | solution 1 for GlobalTheory.MemLoc.PhiImage.phi_xi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T08:09:52.04956+00:00
-- url     : https://prove2.me/submissions/1fd20104-9f03-410c-8d7b-def612212073

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_4e.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsCrisP
import Definitions.hex_4f.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_Acris0TorsionFree
import Definitions.hex_3d.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AcrisMembershipSpanIff
import Definitions.hex_58.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FontaineThetaEqZeroIffFontaineXiElementDvd
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_4e.hex_4f.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrisMaps
import Definitions.hex_65.hex_fa.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrisMapsLoc
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_07.hex_70.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLimitSeries
import Definitions.hex_b1.hex_da.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FrobeniusAcrisDecompositionMuPower
import Theorems.hex_29.hex_d1.Thm_GlobalTheory_MemLoc_PhiImage_geom_sum_one_add
import Theorems.hex_7e.hex_f6.Thm_FrobeniusTeichmuller_Bridge_phiA_teich
import Theorems.hex_fd.hex_32.Thm_GlobalTheory_RingIface_phiA_teich


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.MemLoc
open scoped Formalism.Per
open GlobalTheory GlobalTheory.MemLoc GlobalTheory.MemLoc.PhiImage
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.MemLoc.PhiImage
theorem _root_.solution (e : Per.Fl l) : ∃ c : Per.Ainf l, Per.φA l (xi e) = l * c + mu e ^ (l - 1) := by
  obtain ⟨c, hc⟩ := geom_sum_one_add (Fact.out : l.Prime) (mu e)
  refine ⟨c, ?_⟩
  rw [← hc, xi, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_pow, mu, sub_add_cancel]
  congr 1
  refine (GlobalTheory.RingIface.phiA_teich l _).trans ?_
  rw [← frobenius_def, ← frobeniusEquiv_apply, RingEquiv.apply_symm_apply]
end GlobalTheory.MemLoc.PhiImage
