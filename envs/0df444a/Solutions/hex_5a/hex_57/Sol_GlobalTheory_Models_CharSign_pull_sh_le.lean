-- Prove2me | solution 1 for GlobalTheory.Models.CharSign.pull_sh_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T18:17:39.762641+00:00
-- url     : https://prove2.me/submissions/c9993421-80be-49d5-bdd8-e0f00e85be3a

import Mathlib
import Definitions.hex_d6.hex_78.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistedModelAdmissibleCocycles
import Definitions.hex_d9.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_OnePlusPowerAssembly
import Definitions.hex_05.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ModelObjAndAbcStatement
import Definitions.hex_82.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PhiGammaLatticeFamiliesShiftInclusion
import Definitions.hex_19.hex_97.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SenMultiplicityShiftLatticeVariablePow
import Definitions.hex_ff.hex_25.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CharacterModelExponentsSignsSenWeight
import Theorems.hex_f2.hex_3b.Thm_GlobalTheory_Models_CharSign_coe_smul
import Theorems.hex_40.hex_d7.Thm_P2M_GlobalTheory_Models_CharSign___zpow_d3c1e834fd18
import Theorems.hex_b9.hex_51.Thm_GlobalTheory_PhiGam_mem_sh_iff_exists


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Models GlobalTheory.Models.CharSign
open GlobalTheory.PhiGam GlobalTheory.AdmLoc GlobalTheory.Models
open scoped LaurentSeries PowerSeries
variable {k : Type} [Field k] {V : Type} [AddCommGroup V] [Module k⸨X⸩ V] [Module k⟦X⟧ V]
  [IsScalarTower k⟦X⟧ k⸨X⸩ V]
variable [Module k V]
namespace GlobalTheory.Models.CharSign
theorem _root_.solution {l : ℕ} (R : RingPG k l) {f : V →ₗ[k] V} (hf : Semi R.φ f) (a : ℤ) (N : Submodule k⟦X⟧ V) :
    pull f (sh a N) ≤ sh (l * a) (pull f N) := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨y, hy, rfl⟩ := mem_sh_iff_exists.1 hx
  obtain ⟨u, hu⟩ := φ_zpow R a
  rw [hf, hu, mul_smul, coe_smul]
  exact Submodule.smul_mem _ _ (mem_sh_iff_exists.2 ⟨f y, Submodule.subset_span ⟨y, hy, rfl⟩, rfl⟩)
end GlobalTheory.Models.CharSign
