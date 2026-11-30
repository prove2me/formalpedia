-- Prove2me | solution 1 for CrystallineSemistableComparison.PostcompositionHomotopy.cpost_homotopy
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T21:09:31.485164+00:00
-- url     : https://prove2.me/submissions/60f979c3-ef65-4e15-8ab3-4c5b7b354c7e

import Mathlib
import Definitions.hex_c7.hex_19.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GalMapMul
import Definitions.hex_62.hex_81.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_BocksteinSheafHomotopy_BocksteinLemmas
import Theorems.hex_83.hex_cd.Thm_GlobalTheory_EtC_cpost_mk


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits CochainComplex CochainComplex.HomComplex
open CrystallineSemistableComparison CrystallineSemistableComparison.PostcompositionHomotopy
open GlobalTheory.EtC
variable {R : Type} [CommRing R]
namespace CrystallineSemistableComparison.PostcompositionHomotopy
theorem _root_.solution (K : Cx R) {I J : Cx R} {f g : I ⟶ J} (h : Homotopy f g) (n : ℤ) (x : CohomologyClass K I n) :
    cpost K (Cocycle.ofHom f) n n (add_zero n) x = cpost K (Cocycle.ofHom g) n n (add_zero n) x := by
  obtain ⟨α, rfl⟩ := x.mk_surjective
  rw [cpost_mk, cpost_mk, ← sub_eq_zero, ← CohomologyClass.mk_sub, CohomologyClass.mk_eq_zero_iff]
  refine ⟨n - 1, by omega, α.1.comp (Cochain.ofHomotopy h) (by omega), ?_⟩
  rw [δ_comp _ _ _ (n + 1) 0 n (by omega) rfl (by omega), δ_ofHomotopy, Cocycle.δ_eq_zero,
    Cochain.zero_comp, smul_zero, add_zero]
  ext p q hpq
  simp [zcomp, Cochain.comp_sub]
end CrystallineSemistableComparison.PostcompositionHomotopy
