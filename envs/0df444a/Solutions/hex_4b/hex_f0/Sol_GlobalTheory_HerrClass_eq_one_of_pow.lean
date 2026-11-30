-- Prove2me | solution 1 for GlobalTheory.HerrClass.eq_one_of_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T19:58:46.494232+00:00
-- url     : https://prove2.me/submissions/57d56230-1618-49f6-8298-cb2629d08ea9

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_29.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicCharacterPadicBasicProperties
import Definitions.hex_5b.hex_47.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCyclotomicTowerLevelGeneratorProperties
import Definitions.hex_db.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_T2SpaceLocalLatticeRepresentationSpace
import Theorems.hex_ad.hex_1b.Thm_GlobalTheory_HerrClass_exists_norm_eq
import Theorems.hex_db.hex_7a.Thm_GlobalTheory_HerrClass_lev_mono
import Theorems.hex_cf.hex_cd.Thm_GlobalTheory_T_padic_norm_zpow_sub_one_padicValInt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HerrClass
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc TensorProduct
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.HerrClass
theorem _root_.solution {j₀ : ℕ} (hj : Lev l j₀) {u : ℚ_[l]} (hu : ‖u - 1‖ ≤ (l : ℝ) ^ (-(j₀ : ℤ)))
    {k : ℕ} (hk : k ≠ 0) (h : u ^ k = 1) : u = 1 := by
  by_contra hne
  obtain ⟨j, hjj, e⟩ := exists_norm_eq (sub_ne_zero.2 hne) hu
  have h1 := GlobalTheory.T.padic_norm_zpow_sub_one_padicValInt l j (lev_mono hj hjj) u e k (by exact_mod_cast hk)
  rw [zpow_natCast, h, sub_self, norm_zero] at h1
  have hl0 : (0 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).pos
  exact absurd h1 (zpow_pos hl0 _).ne
end GlobalTheory.HerrClass
