-- Prove2me | solution 1 for GlobalTheory.UnitaryBC.Model.locComp_triv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T06:08:17.872585+00:00
-- url     : https://prove2.me/submissions/7b611009-6a05-416c-8254-5753d9320740

import Mathlib
import Definitions.hex_e1.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BaseChangeDefiniteUnitary_20665dd4fcc731d3
import Definitions.hex_76.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyEquivMultiProdOne
import Definitions.hex_8b.hex_59.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCompactLatticeGL
import Definitions.hex_44.hex_57.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__InfOfIsBaseChange_9978331559b55c47
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions
open GlobalTheory GlobalTheory.UnitaryBC GlobalTheory.UnitaryBC.Model
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
namespace GlobalTheory.UnitaryBC.Model
theorem _root_.solution (w : HeightOneSpectrum (𝓞 E)) :
    IsLocCompGL (Submodule.span ℂ {oneFn E n}) w (SmIrr.triv _) :=
  ⟨LinearMap.toSpanSingleton ℂ _ (oneFn E n),
    fun h => oneFn_ne_zero ((one_smul ℂ _).symm.trans (LinearMap.congr_fun h (1 : ℂ))),
    fun _ => Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _), fun _ _ => rfl⟩
end GlobalTheory.UnitaryBC.Model
