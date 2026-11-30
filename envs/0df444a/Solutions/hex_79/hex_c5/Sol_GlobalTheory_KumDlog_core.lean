-- Prove2me | solution 1 for GlobalTheory.KumDlog.core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T18:47:45.499674+00:00
-- url     : https://prove2.me/submissions/a5bee1ee-ff48-4f2a-ab6f-bd3ff4e20ed8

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
import Theorems.hex_65.hex_72.Thm_GlobalTheory_KumDlog_emb_mem_Lev
import Theorems.hex_10.hex_9e.Thm_GlobalTheory_KumDlog_p_ne
import Theorems.hex_ab.hex_4f.Thm_GlobalTheory_KumDlog_der_zeta_pow
import Theorems.hex_7d.hex_46.Thm_GlobalTheory_KumDlog_exists_ders
import Theorems.hex_10.hex_db.Thm_GlobalTheory_KumDlog_Hinf_le
import Theorems.hex_0d.hex_24.Thm_GlobalTheory_KumDlog_IsDer_pow
import Theorems.hex_38.hex_ad.Thm_GlobalTheory_KumDlog_Lev_int
import Theorems.hex_2f.hex_f5.Thm_GlobalTheory_KumDlog_Lev_le_FixI
import Theorems.hex_8c.hex_e8.Thm_GlobalTheory_KumDlog_int_add
import Theorems.hex_cb.hex_84.Thm_GlobalTheory_KumDlog_int_congr
import Theorems.hex_86.hex_cf.Thm_GlobalTheory_KumDlog_int_gal
import Theorems.hex_27.hex_9a.Thm_GlobalTheory_KumDlog_int_int
import Theorems.hex_9d.hex_d3.Thm_GlobalTheory_KumDlog_int_mul
import Theorems.hex_ec.hex_e3.Thm_GlobalTheory_KumDlog_int_nat
import Theorems.hex_ea.hex_7f.Thm_GlobalTheory_KumDlog_int_of_pow
import Theorems.hex_c2.hex_7b.Thm_GlobalTheory_KumDlog_int_pow
import Theorems.hex_83.hex_6d.Thm_GlobalTheory_KumDlog_int_qq
import Theorems.hex_53.hex_2d.Thm_GlobalTheory_KumDlog_int_qq_inv
import Theorems.hex_95.hex_b3.Thm_GlobalTheory_KumDlog_int_sub
import Theorems.hex_fb.hex_b2.Thm_GlobalTheory_KumDlog_int_zeta
import Theorems.hex_13.hex_c9.Thm_GlobalTheory_KumDlog_int_zeta_inv
import Theorems.hex_2c.hex_5f.Thm_GlobalTheory_KumDlog_ppow_pos
import Theorems.hex_44.hex_16.Thm_GlobalTheory_KumDlog_qq_ne
import Theorems.hex_9a.hex_2a.Thm_GlobalTheory_KumDlog_zeta_mem_Lev
import Theorems.hex_1a.hex_33.Thm_GlobalTheory_KumDlog_zeta_ne
import Theorems.hex_7d.hex_ac.Thm_GlobalTheory_T_kaehler_relation_derivationModIntegral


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
theorem _root_.solution (hp2 : p ≠ 2) (hΩ : IsClo p Ω) (T : Tower p Ω) (n : ℕ) (hn : 1 ≤ n)
    (ι : On p n →ₐ[O0 p] Ω) (hι : IsEmb T n ι) (u A B : On p n)
    (hrel : (xn p n * yn p n) • KaehlerDifferential.D (O0 p) (On p n) u =
      (xn p n * A) • KaehlerDifferential.D (O0 p) (On p n) (yn p n) +
      (yn p n * B) • KaehlerDifferential.D (O0 p) (On p n) (xn p n))
    {r : Ω} (hr : r ^ (p ^ n) = ι u) {a lz lq : Gal p Ω → ZMod (p ^ n)}
    (ha : IsKum T n (Gn T n) r a)
    (hz : IsKum T n (Gn T n) (T.ζ (2 * n)) lz) (hq : IsKum T n (Gn T n) (T.qq (2 * n)) lq) :
    Cob1 n (Gn T n) (fun g => (p : Ω) ^ 6 *
      (ι u * ((a g).val : Ω) - ι A * ((lq g).val : Ω) - ι B * ((lz g).val : Ω))) := by
  have hL := emb_mem_Lev hΩ hn hι
  have hI : ∀ x, IsInt p (ι x) := fun x => Lev_int T n _ (hL x)
  have hrI : IsInt p r := int_of_pow (ppow_pos n) (hr ▸ hI u)
  obtain ⟨Dz, Dq, hDz, hDq, w1, w2, w3, w4, hE⟩ := exists_ders hp2 hΩ T n hn hrI ha hz hq
  have hC : ∀ x ∈ FixI (Hfix T r), IsInt p x := fun x hx => hx.1
  have hLC : Lev T n ≤ FixI (Hfix T r) := Lev_le_FixI T n (le_trans inf_le_left (Hinf_le T n))
  have hrC : r ∈ FixI (Hfix T r) := ⟨hrI, fun h hh => hh.2⟩
  have kz := GlobalTheory.T.kaehler_relation_derivationModIntegral p Ω n ι _ hC (fun x => hLC (hL x)) Dz hDz _ _ _ _ _ _ hrel
  have kq := GlobalTheory.T.kaehler_relation_derivationModIntegral p Ω n ι _ hC (fun x => hLC (hL x)) Dq hDq _ _ _ _ _ _ hrel
  simp only [map_mul, hι.1, hι.2] at kz kq
  have z0 := zeta_ne T n
  have q0 := qq_ne T n
  have p0 := p_ne T
  have inv := int_mul (int_zeta_inv T n) (int_qq_inv T n)
  obtain ⟨N, hN⟩ : ∃ N, p ^ n = N + 1 := ⟨p ^ n - 1, by have := ppow_pos (p := p) n; omega⟩
  have hN' : ((N + 1 : ℕ) : Ω) = (p : Ω) ^ n := by rw [← hN]; push_cast; rfl
  have pz := hDz.pow hC hrC N
  have pq := hDq.pow hC hrC N
  rw [hN', ← hN, hr] at pz pq
  have Ez : IsInt p ((p : Ω) ^ n * (r ^ N * Dz r) - ι B * (p ^ 4 / p ^ n)) := by
    refine int_congr (int_sub (int_mul inv (int_add (int_add kz
      (int_mul (int_mul (int_zeta T n) (hI A)) w2)) (int_mul (int_mul (int_qq T n) (hI B)) w1))) pz) ?_
    field_simp
    ring
  have Eq : IsInt p ((p : Ω) ^ n * (r ^ N * Dq r) - ι A * (p ^ 4 / p ^ n)) := by
    refine int_congr (int_sub (int_mul inv (int_add (int_add kq
      (int_mul (int_mul (int_zeta T n) (hI A)) w4)) (int_mul (int_mul (int_qq T n) (hI B)) w3))) pq) ?_
    field_simp
    ring
  have p2 : IsInt p ((p : Ω) ^ 2) := int_pow (int_nat p) 2
  refine ⟨_, int_mul p2 Ez, fun g hg => ?_⟩
  obtain ⟨s, t, hst⟩ := hE g hg
  have hfix : ∀ x, g (ι x) = ι x := fun x => (Lev_le_FixI T n le_rfl (hL x)).2 g hg
  have zC := hLC (zeta_mem_Lev T n)
  have b1 := int_add (hDz.2.1 _ (pow_mem zC (a g).val) _ hrC)
    (int_mul hrI (der_zeta_pow hDz hC zC w1 (a g).val))
  rw [← ha g hg] at b1
  have b2 := int_mul (int_pow (int_gal g hrI) N) (int_sub hst (int_mul p2 b1))
  have gz := int_gal g Ez
  have gq := int_gal g Eq
  have pn : IsInt p ((p : Ω) ^ n) := int_pow (int_nat p) n
  have p6 : IsInt p ((p : Ω) ^ 6) := int_pow (int_nat p) 6
  refine ⟨_, int_add (int_add (int_add (int_add b2
    (int_mul (int_mul (int_add (int_nat (lz g).val) (int_mul pn (int_int s))) p2) gz))
    (int_mul (int_mul (int_add (int_nat (lq g).val) (int_mul pn (int_int t))) p2) gq))
    (int_mul (int_mul p6 (hI B)) (int_int s))) (int_mul (int_mul p6 (hI A)) (int_int t)), ?_⟩
  simp only [map_sub, map_mul, map_div₀, map_pow, map_natCast, hfix]
  have c1 : g r ^ N * T.ζ n ^ (a g).val = r ^ N := by
    rw [ha g hg, mul_pow, mul_right_comm, ← pow_succ, ← hN, ← pow_mul, mul_comm (a g).val, pow_mul,
      (T.prim n).pow_eq_one, one_pow, one_mul]
  have c2 : r ^ N * r = ι u := by rw [← pow_succ, ← hN, hr]
  rw [two_mul, pow_add]
  have hQ : (p : Ω) ^ n * ((p : Ω) ^ 4 / (p : Ω) ^ n) = (p : Ω) ^ 4 :=
    mul_div_cancel₀ _ (pow_ne_zero _ p0)
  generalize (p : Ω) ^ 4 / (p : Ω) ^ n = Q at *
  generalize (p : Ω) ^ n = P at *
  linear_combination (-(p : Ω) ^ 2 * P * Dz r - (p : Ω) ^ 6 * r * ((a g).val : Ω)) * c1 -
    (p : Ω) ^ 6 * ((a g).val : Ω) * c2 +
    (-(p : Ω) ^ 2 * r * ((a g).val : Ω) * (g r ^ N * T.ζ n ^ (a g).val) +
      (((lz g).val : Ω) + P * s) * (p : Ω) ^ 2 * ι B + (((lq g).val : Ω) + P * t) * (p : Ω) ^ 2 * ι A) * hQ
end GlobalTheory.KumDlog
