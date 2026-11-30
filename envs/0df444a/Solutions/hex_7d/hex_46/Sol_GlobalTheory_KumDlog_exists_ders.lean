-- Prove2me | solution 1 for GlobalTheory.KumDlog.exists_ders
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T18:44:41.252604+00:00
-- url     : https://prove2.me/submissions/f40b7264-8e66-413d-a78e-f7173c25efd7

import Mathlib
import Definitions.hex_6a.hex_90.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotCoboundaryConstantOne
import Definitions.hex_95.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerTowerQqPowLevelEqQ
import Definitions.hex_f5.hex_53.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsIntPrimeDivRootOfUnitySubOnePowStatement
import Definitions.hex_bf.hex_69.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsAlmostGaloisCoordinatesStatement
import Definitions.hex_1b.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TraceTowerAlmostDualBasesAdjoinKummerRootStatement
import Definitions.hex_8c.hex_03.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDerivationModIntegralExtensionPCubeStatement
import Definitions.hex_5e.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DerivationModIntegralAlmostDualPSqIsIntStatement
import Definitions.hex_9b.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TowerLevelEmbeddingInjectiveRangeAdjoinRootsStatement
import Definitions.hex_6f.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TowerGaloisFixedEqDivLevelElementsStatement
import Definitions.hex_36.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TowerLevelAdjoinRootsIntegrallyClosedQuotientStatement
import Definitions.hex_fc.hex_36.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDlogDerivationsTowerLevelModIntegralStatement
import Definitions.hex_9d.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDlogDerivationsGluedTowerLevelsStatement
import Definitions.hex_a5.hex_12.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KaehlerRelationDerivationModIntegralStatement
import Definitions.hex_80.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TowerGnExponentsKummerCochainsStatement
import Definitions.hex_77.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerCochainEqDlogCombinationFiniteLevel
import Theorems.hex_04.hex_4a.Thm_GlobalTheory_KumDlog_gal_mem_fix
import Theorems.hex_c8.hex_d8.Thm_GlobalTheory_KumDlog_fix_mem_Lev
import Theorems.hex_ab.hex_4f.Thm_GlobalTheory_KumDlog_der_zeta_pow
import Theorems.hex_10.hex_db.Thm_GlobalTheory_KumDlog_Hinf_le
import Theorems.hex_ce.hex_8d.Thm_GlobalTheory_KumDlog_IsDer_adjoin
import Theorems.hex_1f.hex_73.Thm_GlobalTheory_KumDlog_IsDer_conj
import Theorems.hex_e9.hex_49.Thm_GlobalTheory_KumDlog_IsDer_smul
import Theorems.hex_d5.hex_c0.Thm_GlobalTheory_KumDlog_IsDer_sub
import Theorems.hex_2f.hex_f5.Thm_GlobalTheory_KumDlog_Lev_le_FixI
import Theorems.hex_af.hex_1b.Thm_GlobalTheory_KumDlog_Lev_mono
import Theorems.hex_8c.hex_e8.Thm_GlobalTheory_KumDlog_int_add
import Theorems.hex_cb.hex_84.Thm_GlobalTheory_KumDlog_int_congr
import Theorems.hex_86.hex_cf.Thm_GlobalTheory_KumDlog_int_gal
import Theorems.hex_9d.hex_d3.Thm_GlobalTheory_KumDlog_int_mul
import Theorems.hex_ec.hex_e3.Thm_GlobalTheory_KumDlog_int_nat
import Theorems.hex_c2.hex_7b.Thm_GlobalTheory_KumDlog_int_pow
import Theorems.hex_83.hex_6d.Thm_GlobalTheory_KumDlog_int_qq
import Theorems.hex_95.hex_b3.Thm_GlobalTheory_KumDlog_int_sub
import Theorems.hex_fb.hex_b2.Thm_GlobalTheory_KumDlog_int_zeta
import Theorems.hex_05.hex_09.Thm_GlobalTheory_KumDlog_qq_mem_Lev
import Theorems.hex_9a.hex_2a.Thm_GlobalTheory_KumDlog_zeta_mem_Lev
import Theorems.hex_0d.hex_d9.Thm_GlobalTheory_T_derivationModIntegral_almostDual_p_sq_isInt
import Theorems.hex_00.hex_85.Thm_GlobalTheory_T_exists_almostGalois_coordinates
import Theorems.hex_17.hex_6c.Thm_GlobalTheory_T_exists_derivationModIntegral_extension_p_cube
import Theorems.hex_c0.hex_79.Thm_GlobalTheory_T_exists_dlog_derivations_glued_tower_levels
import Theorems.hex_32.hex_5f.Thm_GlobalTheory_T_exists_dlog_derivations_towerLevel_mod_integral
import Theorems.hex_7d.hex_be.Thm_GlobalTheory_T_towerGn_exponents_kummer_cochains
import Theorems.hex_2b.hex_d7.Thm_GlobalTheory_T_traceTower_almostDualBases_adjoin_kummer_root


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.K5
noncomputable section
open GlobalTheory GlobalTheory.KumDlog
variable {p : ℕ} [Fact p.Prime] {Ω : Type} [Field Ω] [Algebra (O0 p) Ω]
namespace GlobalTheory.KumDlog
theorem _root_.solution (hp2 : p ≠ 2) (hΩ : IsClo p Ω) (T : Tower p Ω) (n : ℕ) (hn : 1 ≤ n) {r : Ω}
    (hr : IsInt p r) {a lz lq : Gal p Ω → ZMod (p ^ n)} (ha : IsKum T n (Gn T n) r a)
    (hz : IsKum T n (Gn T n) (T.ζ (2 * n)) lz) (hq : IsKum T n (Gn T n) (T.qq (2 * n)) lq) :
    ∃ Dz Dq : Ω → Ω, IsDer (FixI (Hfix T r)) Dz ∧ IsDer (FixI (Hfix T r)) Dq ∧
      IsInt p (Dz (T.ζ n) - (p : Ω) ^ 4 / p ^ n * T.ζ n) ∧ IsInt p (Dz (T.qq n)) ∧
      IsInt p (Dq (T.ζ n)) ∧ IsInt p (Dq (T.qq n) - (p : Ω) ^ 4 / p ^ n * T.qq n) ∧
      ∀ g ∈ Gn T n, ∃ s t : ℤ, IsInt p ((p : Ω) ^ 2 * (Dz (g r) -
        (1 + p ^ n * ((lz g).val : Ω) + p ^ (2 * n) * s) * g (Dz r) -
        (p ^ n * ((lq g).val : Ω) + p ^ (2 * n) * t) * g (Dq r))) := by
  have hH : ∀ h ∈ Hinf T, ∃ i : ℕ, h r = T.ζ n ^ i * r := fun h hh => ⟨_, ha h (Hinf_le T n hh)⟩
  obtain ⟨ι, _, u, v, hu, hv, huv, h0⟩ := GlobalTheory.T.exists_almostGalois_coordinates p hp2 Ω hΩ T n r hr hH
  obtain ⟨tr, hd⟩ := GlobalTheory.T.traceTower_almostDualBases_adjoin_kummer_root p Ω T n r hr hH ι u v hu hv huv h0
  obtain ⟨dz, dq, hdz, hdq, hval⟩ := GlobalTheory.T.exists_dlog_derivations_glued_tower_levels p Ω hΩ T _ (fix_mem_Lev hΩ T)
    (fun m hm => GlobalTheory.T.exists_dlog_derivations_towerLevel_mod_integral p Ω hΩ T m hm)
  obtain ⟨Dz, hDz, ez⟩ := GlobalTheory.T.exists_derivationModIntegral_extension_p_cube p Ω _ _ ι u v tr hd dz hdz
  obtain ⟨Dq, hDq, eq⟩ := GlobalTheory.T.exists_derivationModIntegral_extension_p_cube p Ω _ _ ι u v tr hd dq hdq
  have hC := hd.2.1
  have hLB : ∀ m, Lev T m ≤ FixI (Hinf T) := fun m => Lev_le_FixI T m (Hinf_le T m)
  have p3 : IsInt p ((p : Ω) ^ 3) := int_pow (int_nat p) 3
  have V : ∀ m, 1 ≤ m → IsInt p (Dz (T.ζ m) - (p : Ω) ^ 4 / p ^ m * T.ζ m) ∧ IsInt p (Dz (T.qq m)) ∧
      IsInt p (Dq (T.ζ m)) ∧ IsInt p (Dq (T.qq m) - (p : Ω) ^ 4 / p ^ m * T.qq m) := by
    intro m hm
    obtain ⟨v1, v2, v3, v4⟩ := hval m hm
    have z := hLB m (zeta_mem_Lev T m)
    have q := hLB m (qq_mem_Lev T m)
    exact ⟨int_congr (int_add (ez _ z) (int_mul p3 v1)) (by ring),
      int_congr (int_add (ez _ q) (int_mul p3 v2)) (by ring),
      int_congr (int_add (eq _ z) (int_mul p3 v3)) (by ring),
      int_congr (int_add (eq _ q) (int_mul p3 v4)) (by ring)⟩
  obtain ⟨w1, w2, w3, w4⟩ := V n hn
  refine ⟨Dz, Dq, hDz, hDq, w1, w2, w3, w4, fun g hg => ?_⟩
  have hrC : r ∈ FixI (Hfix T r) := ⟨hr, fun h hh => hh.2⟩
  have hex : ∀ kl : ι × ι, ∃ m, tr (u kl.2 * (r * v kl.1)) ∈ Lev T m := fun kl =>
    fix_mem_Lev hΩ T _ (hd.2.2.2.2.1 _ (mul_mem (hu _) (mul_mem hrC (hv _))))
  choose M hM using hex
  obtain ⟨m, hm2, hmM⟩ : ∃ m, 2 * n ≤ m ∧ ∀ kl, M kl ≤ m :=
    ⟨max (2 * n) (Finset.univ.sup M), le_max_left _ _, fun kl =>
      le_trans (Finset.le_sup (f := M) (Finset.mem_univ kl)) (le_max_right _ _)⟩
  obtain ⟨i, j, s, t, e1, e2, hi, hj⟩ := GlobalTheory.T.towerGn_exponents_kummer_cochains p Ω T n m hm2 lz lq hz hq g hg
  obtain ⟨y1, y2, y3, y4⟩ := V m (by omega)
  have zC := hd.1 (hLB m (zeta_mem_Lev T m))
  have qC := hd.1 (hLB m (qq_mem_Lev T m))
  have hD' := ((hDz.conj g (gal_mem_fix ha hz hq hg)).sub (hDz.smul (int_nat i))).sub
    (hDq.smul (int_nat j))
  have hvan := hD'.adjoin hC (t := {T.ζ m, T.qq m}) (by rintro x (rfl | rfl); exacts [zC, qC]) (by
    rintro x (rfl | rfl)
    · have a1 := int_gal g.symm (der_zeta_pow hDz hC zC y1 i)
      rw [← e1] at a1
      refine int_congr (int_sub (int_sub a1 (int_mul (int_nat i) y1)) (int_mul (int_nat j) y3)) ?_
      simp only [map_sub, map_mul, map_div₀, map_pow, map_natCast, AlgEquiv.symm_apply_apply]
      ring
    · have a1 := int_add (int_add (hDz.2.1 _ (pow_mem zC j) _ qC)
        (int_mul (int_pow (int_zeta T m) j) y2)) (int_mul (int_qq T m) (der_zeta_pow hDz hC zC y1 j))
      have a2 : IsInt p (Dz (g (T.qq m)) - j * ((p : Ω) ^ 4 / p ^ m) * g (T.qq m)) := by
        rw [e2]; exact int_congr a1 (by ring)
      have a3 := int_gal g.symm a2
      refine int_congr (int_sub (int_sub a3 (int_mul (int_nat i) y2)) (int_mul (int_nat j) y4)) ?_
      simp only [map_sub, map_mul, map_div₀, map_pow, map_natCast, AlgEquiv.symm_apply_apply]
      ring)
  have hU := GlobalTheory.T.derivationModIntegral_almostDual_p_sq_isInt p Ω _ _ ι u v tr hd _ hD' r hrC
    (fun k l => hvan _ (Lev_mono T (hmM (k, l)) (hM (k, l))))
  refine ⟨s, t, int_congr (int_gal g hU) ?_⟩
  have hi' : (i : Ω) = 1 + p ^ n * ((lz g).val : Ω) + p ^ (2 * n) * s := by
    have := congrArg (Int.cast : ℤ → Ω) hi
    push_cast at this
    simpa using this
  have hj' : (j : Ω) = p ^ n * ((lq g).val : Ω) + p ^ (2 * n) * t := by
    have := congrArg (Int.cast : ℤ → Ω) hj
    push_cast at this
    simpa using this
  rw [← hi', ← hj']
  simp only [map_sub, map_mul, map_pow, map_natCast, AlgEquiv.apply_symm_apply]
end GlobalTheory.KumDlog
