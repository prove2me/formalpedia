-- Prove2me | solution 2 for GlobalTheory.ThK.Dbl.exists_h90_eq_of_normOne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T01:13:27.590478+00:00
-- url     : https://prove2.me/submissions/3e0db128-7dce-4ff0-b5db-25ef08f863cc

import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_48.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NotIsCompactUnivFv
import Definitions.hex_ab.hex_78.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ContinuousInfiniteAdeleMap
import Definitions.hex_07.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_Hilbert90AdeleRingTensorQuadratic
import Definitions.hex_a7.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AbsNormPrimeIffInertiaDegEqOneAndFiniteRamified
import Definitions.hex_84.hex_e9.Def_Development_WeilBound_ThetaLifts_LatticeBasics_ConstHecke
import Definitions.hex_5b.hex_4f.Def_Development_WeilBound_ThetaLifts_LatticeBasics_ConstIdele
import Theorems.hex_12.hex_39.Thm_GlobalTheory_ThK_Dbl_cA_eq
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_73.hex_c8.Thm_GlobalTheory_AdLat_hilbert90_adeleRing_tensor_quadratic
import Theorems.hex_43.hex_8c.Thm_GlobalTheory_WeilM_hilbertNinetyQuotientHom_eq_iff
import Theorems.hex_29.hex_26.Thm_GlobalTheory_WeilM_mem_normOne
import Theorems.hex_c3.hex_3f.Thm_P2M_GlobalTheory_IdemSupport_Comparison__conj_4f83c64c4ad3
import Theorems.hex_18.hex_76.Thm_P2M_GlobalTheory_UnitaryHeckeBaseChange_Comparison__conj_19ccfbdd0c08


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl
open scoped TensorProduct
open NumberField IsDedekindDomain Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open GlobalTheory.UnitaryHeckeBaseChange (toAdele adeleEquiv cP)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
namespace GlobalTheory.ThK.Dbl
theorem _root_.solution (h : IsCMExt F E σ) (u : normOne (cA σ)) : ∃ z, h90 (cA σ) z = u := by
  obtain ⟨_, rfl⟩ := (GlobalTheory.UnitaryHeckeBaseChange.isCMExt_iff σ).1 h
  have := h.2.1
  obtain ⟨z, hz⟩ := GlobalTheory.AdLat.hilbert90_adeleRing_tensor_quadratic F E (GlobalTheory.IndefiniteRowSideFullHecke.UnitaryHeckeCharacterIdele.conj F E) h.2.2.1 (fun e => by
    obtain ⟨w⟩ : Nonempty (InfinitePlace E) := inferInstance
    refine InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex w) (InfinitePlace.isReal_iff.2 ?_)
    refine RingHom.ext fun x => ?_
    have := h.2.2.2 w.embedding x
    rw [e] at this
    exact this.symm) u.1 (by have := mem_normOne.1 u.2; rwa [cA_eq] at this)
  exact ⟨z, hilbertNinetyQuotientHom_eq_iff.2 (by rw [cA_eq]; exact hz.symm)⟩
end GlobalTheory.ThK.Dbl
