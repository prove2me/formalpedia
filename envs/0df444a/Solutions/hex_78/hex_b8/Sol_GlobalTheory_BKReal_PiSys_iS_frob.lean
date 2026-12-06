-- Prove2me | solution 1 for GlobalTheory.BKReal.PiSys.iS_frob
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T06:53:01.964419+00:00
-- url     : https://prove2.me/submissions/52f47d25-c143-4d50-b45b-f3a08093c7ca

import Mathlib
import Definitions.hex_be.hex_16.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsGenIsUnitSub
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_4e.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsCrisP
import Definitions.hex_4e.hex_4f.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrisMaps
import Definitions.hex_65.hex_fa.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrisMapsLoc
import Definitions.hex_09.hex_e9.Def_Development_AbelianVarietyTheory_CrystallinePeriods_AdicMaps
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_6c.hex_88.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsSumMonomialAdd
import Theorems.hex_c4.hex_7c.Thm_GlobalTheory_BKReal_ringHom_ext_S
import Theorems.hex_ca.hex_80.Thm_GlobalTheory_BKReal_frobOCr_toOCr
import Theorems.hex_c7.hex_5f.Thm_GlobalTheory_BKReal_sep_OCr
import Theorems.hex_9f.hex_b2.Thm_GlobalTheory_BKReal_PiSys_iS_of_mem
import Theorems.hex_1d.hex_46.Thm_GlobalTheory_BKReal_PiSys_iA_frob
import Theorems.hex_37.hex_1e.Thm_GlobalTheory_BK_frob_mem_A
import Theorems.hex_e2.hex_dc.Thm_GlobalTheory_BK_frob_mem_S
import Theorems.hex_b9.hex_eb.Thm_GlobalTheory_ExpImage_Lifts_frob
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK Filter Topology
open scoped Formalism.Per
open GlobalTheory GlobalTheory.BKReal
variable {l : ℕ} [hl : Fact l.Prime]
variable {a : ℕ} [NeZero a] {O : Type} [CommRing O] [Algebra ℤ_[l] O] (t : Wq l a →ₐ[ℤ_[l]] O)
variable [Module.Free ℤ_[l] O] [Module.Finite ℤ_[l] O]
open GlobalTheory.BKReal.PiSys
variable {e : ℕ} [NeZero e] (O) (K : Type) [NormedField K] [IsUltrametricDist K] [Algebra O K]
  [IsUnitBall O K] [NormedAlgebra ℚ_[l] K] (ϖ : PiSys l e)
namespace GlobalTheory.BKReal.PiSys
theorem _root_.solution (f : S O K e) : ϖ.iS O K ⟨frob K l f, frob_mem_S l f.2⟩ = frobOCr l O (ϖ.iS O K f) := by
  refine RingHom.congr_fun (ringHom_ext_S l e (fun _ => nat_cancel_OCr hl.out.ne_zero) sep_OCr
    ((ϖ.iS O K).toRingHom.comp (((frob K l).toRingHom.restrict (S O K e) (S O K e) fun _ h => frob_mem_S l h)))
    ((frobOCr l O).toRingHom.comp (ϖ.iS O K).toRingHom) fun x => ?_) f
  change ϖ.iS O K ⟨frob K l x, _⟩ = frobOCr l O (ϖ.iS O K ⟨x, _⟩)
  rw [ϖ.iS_of_mem O K (frob_mem_A l x.2), ϖ.iS_of_mem O K x.2, iA_frob, frobOCr_toOCr]
end GlobalTheory.BKReal.PiSys
