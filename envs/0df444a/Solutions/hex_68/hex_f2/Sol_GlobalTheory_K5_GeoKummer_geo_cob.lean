-- Prove2me | solution 1 for GlobalTheory.K5.GeoKummer.geo_cob
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T08:31:41.729472+00:00
-- url     : https://prove2.me/submissions/0910c2bf-2153-4a84-be53-dc3cdcc1b497

import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_f1.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KaehlerDRootTwist
import Definitions.hex_be.hex_32.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TorsionKaehlerSpanDlogIndepStatement
import Definitions.hex_3b.hex_26.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SmulKaehlerDReparametrizationEqStatement
import Definitions.hex_04.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerCocycleValueExpansionEqLogDerivSmul
import Theorems.hex_87.hex_19.Thm_GlobalTheory_K5_GeoKummer_kaehler_map_ex
import Theorems.hex_a2.hex_61.Thm_P2M_GlobalTheory_K5_GeoKummer_zeta_pow_add__bb07dcf6218d
import Theorems.hex_c8.hex_dd.Thm_P2M_GlobalTheory_K5_GeoKummer_qq_pow_add__0be36986118a
import Theorems.hex_11.hex_7a.Thm_GlobalTheory_K5_GeoKummer_isInt_qq
import Theorems.hex_96.hex_bd.Thm_GlobalTheory_K5_GeoKummer_isInt_zeta
import Theorems.hex_6f.hex_14.Thm_GlobalTheory_K5_GeoKummer_isInt_psi
import Theorems.hex_f2.hex_ef.Thm_GlobalTheory_K5_GeoKummer_psi_fix
import Theorems.hex_f0.hex_e9.Thm_GlobalTheory_K5_GeoKummer_exists_root_alg
import Theorems.hex_b3.hex_43.Thm_GlobalTheory_K5_GeoKummer_d_psi
import Theorems.hex_ed.hex_51.Thm_GlobalTheory_K5_Basic_isInt_intCast
import Theorems.hex_fe.hex_d1.Thm_GlobalTheory_K5_Basic_isUnit_qO
import Theorems.hex_43.hex_3a.Thm_GlobalTheory_K5_Basic_mem_gn
import Theorems.hex_5f.hex_e1.Thm_GlobalTheory_K5_Basic_qq_pow
import Theorems.hex_e5.hex_22.Thm_GlobalTheory_K5_kaehlerD_root_twist
import Theorems.hex_c3.hex_f4.Thm_GlobalTheory_T_torsion_kaehler_span_dlog_indep


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups
open GlobalTheory.KZ GlobalTheory.Glue GlobalTheory.K5 GlobalTheory.KummerEisensteinGalois
open GlobalTheory GlobalTheory.K5 GlobalTheory.K5.GeoKummer
open Polynomial
variable {p : ℕ} [hp : Fact p.Prime] {Ω : Type} [Field Ω] [Algebra (O0 p) Ω]
set_option maxHeartbeats 2000000
namespace GlobalTheory.K5.GeoKummer
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∃ c : ℕ, ∀ (Ω : Type) [Field Ω] [Algebra (O0 p) Ω], IsClo p Ω → ∀ (T : GlobalTheory.K5.Tower p Ω) (L n : ℕ), n ≤ L → 1 ≤ n → ∀ (ψ : O0 p →+* Ω), IsReb T L ψ → ∀ (cw : ℤ → Ω) (w w' r : Ω), Ev ψ cw w w' → w ≠ 0 → IsInt p w⁻¹ → r ^ (p ^ n) = w →
  ∀ a lq : Gal p Ω → ZMod (p ^ n), IsKum T n (Ggeo p Ω ⊓ Gn T L) r a → IsKum T n (Ggeo p Ω ⊓ Gn T L) (T.qq (L + n)) lq →
  Cob1 n (Ggeo p Ω ⊓ Gn T L) (fun g => (p : Ω) ^ c * ((a g).val : Ω) - (p : Ω) ^ c * (w' / w) * ((lq g).val : Ω)) := by
  intro p _ hp2
  obtain ⟨c, hc⟩ := GlobalTheory.T.torsion_kaehler_span_dlog_indep p hp2
  refine ⟨2 * c + 1, ?_⟩
  intro Ω _ _ hΩ T L n hnL hn ψ hψ cw w w' r hEv hw0 hwi hr a lq ha hlq
  obtain ⟨d, e, A, he, -, hwe, hw'e⟩ := hEv
  have hNpos : 0 < p ^ n := pow_pos (Fact.out : p.Prime).pos n
  have hN1 : 1 ≤ p ^ n := hNpos
  have hLpos : 0 < p ^ L := pow_pos (Fact.out : p.Prime).pos L
  have hL1 : 1 ≤ p ^ L := hLpos
  let qinv : O0 p := ((Basic.isUnit_qO p).unit⁻¹ : (O0 p)ˣ)
  have hqinv : algebraMap (O0 p) Ω (qO p) * algebraMap (O0 p) Ω qinv = 1 := by
    rw [← map_mul, IsUnit.mul_val_inv, map_one]

  let z : integralClosure (O0 p) Ω := ⟨T.ζ n, isInt_zeta T n⟩
  let zi : integralClosure (O0 p) Ω := ⟨T.ζ n ^ (p ^ n - 1), (isInt_zeta T n).pow _⟩
  let qn : integralClosure (O0 p) Ω := ⟨T.qq n, isInt_qq T n⟩
  let qi : integralClosure (O0 p) Ω := ⟨T.qq n ^ (p ^ n - 1) * algebraMap (O0 p) Ω qinv,
    ((isInt_qq T n).pow _).mul isIntegral_algebraMap⟩
  let qL : integralClosure (O0 p) Ω := ⟨T.qq L, isInt_qq T L⟩
  let qLi : integralClosure (O0 p) Ω := ⟨T.qq L ^ (p ^ L - 1) * algebraMap (O0 p) Ω qinv,
    ((isInt_qq T L).pow _).mul isIntegral_algebraMap⟩
  let qN : integralClosure (O0 p) Ω := ⟨T.qq (L + n), isInt_qq T (L + n)⟩
  have hzzi : z * zi = 1 := by
    apply Subtype.ext
    show T.ζ n * T.ζ n ^ (p ^ n - 1) = 1
    rw [← pow_succ', Nat.sub_add_cancel hN1, (T.prim n).pow_eq_one]
  have hqqi : qn * qi = 1 := by
    apply Subtype.ext
    show T.qq n * (T.qq n ^ (p ^ n - 1) * algebraMap (O0 p) Ω qinv) = 1
    rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel hN1, Basic.qq_pow, hqinv]
  have hqL : qL * qLi = 1 := by
    apply Subtype.ext
    show T.qq L * (T.qq L ^ (p ^ L - 1) * algebraMap (O0 p) Ω qinv) = 1
    rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel hL1, Basic.qq_pow, hqinv]
  have hqN : qN ^ (p ^ n) = qL := Subtype.ext (by
    show T.qq (L + n) ^ p ^ n = T.qq L; exact qq_pow_add' T L n)
  let ζS : (integralClosure (O0 p) Ω)ˣ := ⟨z, zi, hzzi, by rw [mul_comm]; exact hzzi⟩
  have hζN : (ζS : integralClosure (O0 p) Ω) ^ (p ^ n) = 1 := by
    apply Subtype.ext
    show T.ζ n ^ p ^ n = 1
    rw [(T.prim n).pow_eq_one]

  have hAI : ∀ t, IsIntegral (O0 p) (ψ (algebraMap (Lau p) (O0 p) (A t))) := fun t => isInt_psi hψ _
  have hA'I : ∀ t, IsIntegral (O0 p) (ψ (algebraMap (Lau p) (O0 p) (thL (A t)))) := fun t => isInt_psi hψ _
  let eS : Fin d → integralClosure (O0 p) Ω := fun t => ⟨e t, (he t).1⟩
  let AS : Fin d → integralClosure (O0 p) Ω := fun t => ⟨_, hAI t⟩
  let A'S : Fin d → integralClosure (O0 p) Ω := fun t => ⟨_, hA'I t⟩
  have hwI : IsIntegral (O0 p) w := by
    rw [hwe]; exact IsIntegral.sum _ fun t _ => (he t).1.mul (hAI t)
  have hw'I : IsIntegral (O0 p) w' := by
    rw [hw'e]; exact IsIntegral.sum _ fun t _ => (he t).1.mul (hA'I t)
  let wS : integralClosure (O0 p) Ω := ⟨w, hwI⟩
  let w'S : integralClosure (O0 p) Ω := ⟨w', hw'I⟩
  let wiS : integralClosure (O0 p) Ω := ⟨w⁻¹, hwi⟩
  have hwwi : wS * wiS = 1 := Subtype.ext (by show w * w⁻¹ = 1; exact mul_inv_cancel₀ hw0)
  have hwS : wS = ∑ t, eS t * AS t := by
    apply Subtype.ext
    rw [AddSubmonoidClass.coe_finset_sum]
    exact hwe
  have hw'S : w'S = ∑ t, eS t * A'S t := by
    apply Subtype.ext
    rw [AddSubmonoidClass.coe_finset_sum]
    exact hw'e
  have hroot : ∀ t, ∃ y : Ω, y ^ (p ^ n) = e t ∧ IsIntegral (O0 p) y ∧ IsAlgZp p y :=
    fun t => exists_root_alg hΩ (he t).1 (he t).2 (p ^ n) hNpos
  choose y hy hyI hyA using hroot
  let yS : Fin d → integralClosure (O0 p) Ω := fun t => ⟨y t, hyI t⟩
  have hyS : ∀ t, yS t ^ (p ^ n) = eS t := fun t => Subtype.ext (hy t)
  have hrI : IsIntegral (O0 p) r := IsIntegral.of_pow hNpos (hr ▸ hwI)
  let r' : integralClosure (O0 p) Ω := ⟨r, hrI⟩
  have hrN : r' ^ (p ^ n) = wS := Subtype.ext hr
  let D := KaehlerDifferential.D (O0 p) (integralClosure (O0 p) Ω)

  have hterm : ∀ t, D (eS t * AS t) = ((eS t * A'S t) * qLi) • D qL + AS t • D (eS t) := by
    intro t
    have h := d_psi hψ (A t) (AS t) (A'S t) qL rfl rfl rfl
    rw [Derivation.leibniz]
    linear_combination (norm := module) (eS t * qLi) • h - (eS t * hqL) • D (AS t)
  have hd : D wS = (w'S * qLi) • D qL + ∑ t, AS t • D (eS t) := by
    rw [hwS, map_sum, Finset.sum_congr rfl (fun t _ => hterm t), Finset.sum_add_distrib,
      ← Finset.sum_smul, hw'S, Finset.sum_mul]
  let η := (1 * r' ^ (p ^ n - 1)) • D r' - (w'S * qLi * qN ^ (p ^ n - 1)) • D qN -
    ∑ t, (AS t * yS t ^ (p ^ n - 1)) • D (yS t)
  have hE : ((p ^ n : ℕ) : integralClosure (O0 p) Ω) • ∑ t, (AS t * yS t ^ (p ^ n - 1)) • D (yS t) =
      ∑ t, AS t • D (eS t) := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    have h := (GlobalTheory.K5.kaehlerD_root_twist (O0 p) _ ζS (yS t) (p ^ n) 0 hN1 hζN).2
    rw [hyS] at h
    rw [← h, smul_smul, smul_smul, smul_smul]
    congr 1
    ring
  have hη : (p ^ n : ℕ) • η = 0 := by
    have h1 := (GlobalTheory.K5.kaehlerD_root_twist (O0 p) _ ζS r' (p ^ n) 0 hN1 hζN).2
    have h2 := (GlobalTheory.K5.kaehlerD_root_twist (O0 p) _ ζS qN (p ^ n) 0 hN1 hζN).2
    rw [hrN] at h1
    rw [hqN] at h2
    rw [← Nat.cast_smul_eq_nsmul (integralClosure (O0 p) Ω)]
    linear_combination (norm := module) h1 - (w'S * qLi) • h2 - hE + hd
  obtain ⟨hF1, hF2⟩ := hc Ω hΩ T n hn z qn zi qi rfl rfl hzzi hqqi
  obtain ⟨x, y0, hxy⟩ := hF1 η hη
  have hpI : IsIntegral (O0 p) (p : Ω) := by
    have h := Basic.isInt_intCast (p := p) (Ω := Ω) (p : ℤ)
    rw [Int.cast_natCast] at h
    exact h
  refine ⟨(p : Ω) ^ (c + 1) * w⁻¹ * (x : Ω), ((hpI.pow _).mul hwi).mul x.2, ?_⟩
  intro g hg
  have hgeo : ∀ v : Ω, IsAlgZp p v → g v = v := (Subgroup.mem_inf.1 hg).1
  have hgL := (Basic.mem_gn T L g).1 (Subgroup.mem_inf.1 hg).2
  have hLn : n + (L - n) = L := by omega
  have hgζ : g (T.ζ n) = T.ζ n := by
    have e0 := zeta_pow_add' T n (L - n)
    rw [hLn] at e0
    rw [← e0, map_pow, hgL.1]
  have hgq : g (T.qq n) = T.qq n := by
    have e0 := qq_pow_add' T n (L - n)
    rw [hLn] at e0
    rw [← e0, map_pow, hgL.2]
  have hgqinv : g (algebraMap (O0 p) Ω qinv) = algebraMap (O0 p) Ω qinv := AlgEquiv.commutes g qinv
  have hgw : g w = w := by
    rw [hwe, map_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [map_mul, hgeo _ (he t).2, psi_fix hψ hgL.2]
  have hgw' : g w' = w' := by
    rw [hw'e, map_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [map_mul, hgeo _ (he t).2, psi_fix hψ hgL.2]
  let gS := (g.toAlgHom).mapIntegralClosure
  obtain ⟨σ, hσ⟩ := kaehler_map_ex (O0 p) _ _ gS
  have hgz : gS z = z := Subtype.ext hgζ
  have hgzi : gS zi = zi := Subtype.ext (by show g (T.ζ n ^ (p ^ n - 1)) = _; rw [map_pow, hgζ])
  have hgqn : gS qn = qn := Subtype.ext hgq
  have hgqi : gS qi = qi := Subtype.ext (by
    show g (T.qq n ^ (p ^ n - 1) * algebraMap (O0 p) Ω qinv) = _; rw [map_mul, map_pow, hgq, hgqinv])
  have hgqLi : gS qLi = qLi := Subtype.ext (by
    show g (T.qq L ^ (p ^ L - 1) * algebraMap (O0 p) Ω qinv) = _; rw [map_mul, map_pow, hgL.2, hgqinv])
  have hgw'S : gS w'S = w'S := Subtype.ext hgw'
  have hgAS : ∀ t, gS (AS t) = AS t := fun t => Subtype.ext (psi_fix hψ hgL.2 _)
  have hgyS : ∀ t, gS (yS t) = yS t := fun t => Subtype.ext (hgeo _ (hyA t))
  have htr : ∀ (s t : integralClosure (O0 p) Ω) (k : ℕ), gS t = (ζS : integralClosure (O0 p) Ω) ^ k * t →
      σ ((s * t ^ (p ^ n - 1)) • D t) =
        gS s • (t ^ (p ^ n - 1) • D t + ((k : integralClosure (O0 p) Ω) * t ^ (p ^ n) * zi) • D z) := by
    intro s t k h
    rw [hσ, map_mul, map_pow, h, mul_smul, (GlobalTheory.K5.kaehlerD_root_twist (O0 p) _ ζS t (p ^ n) k hN1 hζN).1]
    rfl
  have hra : gS r' = (ζS : integralClosure (O0 p) Ω) ^ (a g).val * r' :=
    Subtype.ext (by show g r = T.ζ n ^ (a g).val * r; exact ha g hg)
  have hqa : gS qN = (ζS : integralClosure (O0 p) Ω) ^ (lq g).val * qN :=
    Subtype.ext (by show g (T.qq (L + n)) = T.ζ n ^ (lq g).val * T.qq (L + n); exact hlq g hg)
  let Aval : integralClosure (O0 p) Ω := ((a g).val : integralClosure (O0 p) Ω) -
    w'S * wiS * ((lq g).val : integralClosure (O0 p) Ω)
  have hσE : σ (∑ t, (AS t * yS t ^ (p ^ n - 1)) • D (yS t)) = ∑ t, (AS t * yS t ^ (p ^ n - 1)) • D (yS t) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [hσ, map_mul, map_pow, hgAS, hgyS]
  have hση : σ η = η + (wS * zi * Aval) • D z := by
    have e1 := htr 1 r' _ hra
    have e2 := htr (w'S * qLi) qN _ hqa
    rw [map_one, hrN] at e1
    rw [map_mul, hgw'S, hgqLi, hqN] at e2
    show σ ((1 * r' ^ (p ^ n - 1)) • D r' - (w'S * qLi * qN ^ (p ^ n - 1)) • D qN -
      ∑ t, (AS t * yS t ^ (p ^ n - 1)) • D (yS t)) = _
    rw [map_sub, map_sub, e1, e2, hσE]
    linear_combination (norm := module)
      ((w'S * zi * ((lq g).val : integralClosure (O0 p) Ω)) * hwwi) • D z -
      ((w'S * zi * ((lq g).val : integralClosure (O0 p) Ω)) * hqL) • D z
  have e1 := congrArg σ hxy
  rw [map_nsmul, hση, map_add, hσ, hσ, map_mul, map_mul, hgz, hgzi, hgqn, hgqi] at e1
  rw [← Nat.cast_smul_eq_nsmul (integralClosure (O0 p) Ω), Nat.cast_pow] at e1 hxy
  have hdiff : ((gS x - x - (p : integralClosure (O0 p) Ω) ^ c * wS * Aval) * zi) • D z +
      ((gS y0 - y0) * qi) • D qn = 0 := by
    linear_combination (norm := module) hxy - e1
  obtain ⟨⟨t, ht⟩, -⟩ := hF2 _ _ hdiff
  have ht' : (p : Ω) ^ c * (g (x : Ω) - x - (p : Ω) ^ c * w *
      (((a g).val : Ω) - w' * w⁻¹ * ((lq g).val : Ω))) =
      (p : Ω) ^ (n - 1) * t := congrArg Subtype.val ht
  have hgwi : g w⁻¹ = w⁻¹ := by rw [map_inv₀, hgw]
  have hww : w * w⁻¹ = 1 := mul_inv_cancel₀ hw0
  have hpn : (p : Ω) ^ n = (p : Ω) ^ (n - 1) * p := by rw [← pow_succ, Nat.sub_add_cancel hn]
  refine ⟨-(w⁻¹ * t), IsIntegral.neg (IsIntegral.mul hwi t.2), ?_⟩
  rw [map_mul, map_mul, map_pow, map_natCast, hgwi, div_eq_mul_inv]
  linear_combination (-(p : Ω) * w⁻¹) * ht' + (-(p : Ω) ^ (2 * c + 1) *
    (((a g).val : Ω) - w' * w⁻¹ * ((lq g).val : Ω))) * hww + (w⁻¹ * t) * hpn
end GlobalTheory.K5.GeoKummer
