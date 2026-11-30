-- Prove2me | solution 1 for LateralTheory.KummerTheory.AW.ev_delta_succ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T19:30:58.712384+00:00
-- url     : https://prove2.me/submissions/95d4d220-37d7-4d78-b969-131646a97753

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_26.hex_9f.Def_Development_EtaleCohomology_KummerTheory_CupAWCutEv
import Theorems.hex_94.hex_43.Thm_LateralTheory_KummerTheory_AW_map_freeGen
import Theorems.hex_e3.hex_e5.Thm_LateralTheory_KummerTheory_AW_ev_eq
import Theorems.hex_1e.hex_e6.Thm_LateralTheory_KummerTheory_AW_sec_map_add
import Theorems.hex_f9.hex_72.Thm_LateralTheory_KummerTheory_AW_sec_map_zsmul
import Theorems.hex_b8.hex_78.Thm_LateralTheory_KummerTheory_AW_sec_map_sum
import Theorems.hex_81.hex_1b.Thm_LateralTheory_KummerTheory_AW_chains_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.KummerTheory LateralTheory.KummerTheory.AW
variable {R : Type} [CommRing R]
variable {E : Spc} {I : Cx R} {n : ℤ}
namespace LateralTheory.KummerTheory.AW
theorem _root_.solution {m : ℤ} (hm : n + 1 = m) (α : Cochain ((chains R).obj E) I n) (p : ℕ) (s t : ℤ)
    (hs : -((p + 1 : ℕ) : ℤ) + n = s) (ht : -((p + 1 : ℕ) : ℤ) + m = t) (U : Scheme.{0}) (x : Sx E (p + 1) U) :
    ev (δ n m α) (p + 1) t ht U x = Sec.map (I.d s t) (ev α (p + 1) s hs U x) +
      m.negOnePow • ∑ i : Fin (p + 2), (-1 : ℤ) ^ (i : ℕ) • ev α p t (by omega) U (x.face i) := by
  rw [ev_eq, δ_v n m hm α _ _ ht s (-(p : ℤ)) (by omega) (by omega), Preadditive.comp_add, Linear.comp_units_smul,
    reassoc_of% (chains_d (R := R) E p), Preadditive.sum_comp]
  refine (sec_map_add _ _ _).trans ?_
  congr 1
  rw [Units.smul_def, Units.smul_def, sec_map_zsmul, sec_map_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Preadditive.zsmul_comp, sec_map_zsmul, ev_eq]
  congr 1
  exact congrArg (Sec.map ((chainsXIso R E p).inv ≫ α.v (-(p : ℤ)) t (by omega))) (map_freeGen (E.δ i) U x)
end LateralTheory.KummerTheory.AW
