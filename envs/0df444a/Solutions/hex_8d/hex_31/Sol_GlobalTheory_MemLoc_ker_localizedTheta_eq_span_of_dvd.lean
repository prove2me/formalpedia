-- Prove2me | solution 1 for GlobalTheory.MemLoc.ker_localizedTheta_eq_span_of_dvd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T06:46:47.774917+00:00
-- url     : https://prove2.me/submissions/4b094978-a124-4972-a766-863902737014

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_4e.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsCrisP
import Definitions.hex_58.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FontaineThetaEqZeroIffFontaineXiElementDvd
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_c8.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_KerThetaLocalizedEqSpanFontaineXiElement
import Theorems.hex_bc.hex_12.Thm_AlgebraMemThetaKernel_Bridge_alg_mem_kerP
import Theorems.hex_58.hex_da.Thm_GlobalTheory_RingBasics_fontaineTheta_eq_zero_of_mem_ker
import Theorems.hex_7c.hex_77.Thm_GlobalTheory_RingIface_X_alg_mem_kerP
import Theorems.hex_2c.hex_54.Thm_GlobalTheory_RingIface_alg_mem_kerP
import Theorems.hex_bc.hex_bc.Thm_GlobalTheory_RingIface_fontaineTheta_algebraMap
import Theorems.hex_66.hex_c3.Thm_ThetaAlgebraMap_Bridge_fontaineTheta_algebraMap
import Theorems.hex_bd.hex_72.Thm_ThetaKernel_Bridge_RingBasics_fontaineTheta_eq_zero_of_mem_ker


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
open GlobalTheory GlobalTheory.MemLoc
namespace GlobalTheory.MemLoc
theorem _root_.solution (l : ℕ) [Fact l.Prime] (x : Per.Ainf l)
    (hx : ∀ a : Per.Ainf l, Per.θ l a = 0 ↔ x ∣ a) :
    Per.kerP l = Ideal.span {algebraMap (Per.Ainf l) (Per.AinfP l) x} := by
  refine le_antisymm (fun y hy => ?_) ?_
  · obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj ((l : ℕ) : Per.Ainf l) y
    have hy' : Per.θP l y = 0 := GlobalTheory.RingBasics.fontaineTheta_eq_zero_of_mem_ker l y (by rwa [pow_one])
    have h0 : Per.θ l a = 0 := by
      have h1 := GlobalTheory.RingIface.fontaineTheta_algebraMap (l := l) a
      rw [← ha, map_mul, hy', zero_mul] at h1
      exact Subtype.ext h1.symm
    obtain ⟨c, rfl⟩ := (hx a).1 h0
    have hu : IsUnit (algebraMap (Per.Ainf l) (Per.AinfP l) ((l : ℕ) : Per.Ainf l) ^ n) :=
      (IsLocalization.Away.algebraMap_isUnit (S := Per.AinfP l) ((l : ℕ) : Per.Ainf l)).pow n
    rw [← Ideal.mul_unit_mem_iff_mem _ hu, ha, map_mul]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
  · rw [Ideal.span_singleton_le_iff_mem]
    exact GlobalTheory.RingIface.alg_mem_kerP (l := l) ((hx x).2 dvd_rfl)
end GlobalTheory.MemLoc
