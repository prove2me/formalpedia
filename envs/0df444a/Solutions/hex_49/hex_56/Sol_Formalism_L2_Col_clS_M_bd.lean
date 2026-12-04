-- Prove2me | solution 1 for Formalism.L2.Col.clS_M_bd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T02:05:13.115802+00:00
-- url     : https://prove2.me/submissions/188175b3-3fd7-4cbe-9544-eb8f28df805b

import Definitions.hex_ef.hex_01.Def_Formalism_LocalToGlobal_Columns_ReductionExistsInLatticeStabilizerHolds
import Definitions.hex_1f.hex_bc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnfoldingEquivalence_CompSymmComp
import Definitions.hex_15.hex_c8.Def_Formalism_LocalToGlobal_Columns_FreePointColumnFormula
import Theorems.hex_a9.hex_f9.Thm_Formalism_L2_Col_free_point_column_formula
import Theorems.hex_7d.hex_4c.Thm_Formalism_L2_Col_clS_bd_mono
import Theorems.hex_e2.hex_ee.Thm_Formalism_L2_Col_clS_bd_int
import Theorems.hex_b0.hex_27.Thm_Formalism_L2_Col_ciIntAt_one
import Theorems.hex_61.hex_43.Thm_Formalism_L2_Col_ciIntAt_zero
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_98.hex_ca.Thm_Formalism_SLP_P_base


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
open Classical
variable {E : Type} [Field E] [NumberField E] [StarRing E] {P : HeightOneSpectrum (𝓞 E)} {q : ℕ} {n' n c : ℕ}
namespace Formalism.L2.Col
theorem _root_.solution {a e : ℕ} {y : HomE E n' n} (hy : ∀ s l, IntAt P ((q : E) ^ a * y (Pi.single s 1) l)) {t : Loc.FC n' (c + 1) n c → E}
    {σ : ℕ} (ht : ∀ p : Loc.FC n' (c + 1) n c, p.1.2.1 - n' < σ → IntAt P ((q : E) ^ (a + (p.1.2.1 - n' + 1) * e) * t p))
    (s' : Fin (n' + (c + 1))) (hs' : s'.1 < n' + σ) (l : Fin (n + c)) :
    IntAt P ((q : E) ^ (a + σ * e) * Loc.xx1 y t (Pi.single s' 1) l) := by
  rw [free_point_column_formula]
  split_ifs with hf
  · have h0 : n' ≤ s'.1 := hf.1
    have h1 : s'.1 - n' < σ := by omega
    exact clS_bd_mono (ht ⟨(l, s'), hf⟩ h1) (Nat.add_le_add_left (Nat.mul_le_mul_right e (by show s'.1 - n' + 1 ≤ σ; omega)) a)
  · unfold PI.UnfoldEquiv.UnitaryGroupMassFormula.base
    split_ifs with h1 h2 h3
    · rw [LinearMap.toMatrix'_apply]
      exact clS_bd_mono (hy ⟨s'.1, h1⟩ ⟨l.1, h2⟩) (Nat.le_add_right _ _)
    · exact clS_bd_int _ ciIntAt_zero
    · exact clS_bd_int _ ciIntAt_one
    · exact clS_bd_int _ ciIntAt_zero
end Formalism.L2.Col
