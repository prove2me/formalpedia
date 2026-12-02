-- Prove2me | solution 1 for SparseSDP.TwoSided.alg7_cost
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-02T16:14:52.622157+00:00
-- url     : https://prove2.me/submissions/91359ec7-2f1e-4e91-8c88-d25bbcfb1562

import Definitions.hex_c4.hex_27.Def_SparseSDP_TwoSided_alg7
import Definitions.hex_ff.hex_66.Def_SparseSDP_TwoSided_Trajectory
import Mathlib
import Theorems.hex_5e.hex_e7.Thm_SparseSDP_TwoSided_alg7_round_cost
open Matrix
open Matrix
namespace SparseSDP.TwoSided
lemma log_lamP_bounds (d k : ℕ) [NeZero d] [NeZero k] (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) :
    1 ≤ lamP k d δ ∧ 0 < Real.log (4*d) ∧ Real.log (4*d) ≤ lamP k d δ ∧
      Real.log (3/δ) ≤ lamP k d δ := by
  have hd : (1 : ℝ) ≤ d := by exact_mod_cast (NeZero.one_le : 1 ≤ d)
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast (NeZero.one_le : 1 ≤ k)
  have h4 : (1 : ℝ) < 4*d := by nlinarith
  have hden : 16*k*d/δ ≥ 16 := by
    rw [ge_iff_le,le_div_iff₀ hδ]
    nlinarith
  have hl : 1 ≤ Real.log (16 : ℝ) := by
    have hh := Real.log_two_gt_d9
    rw [show (16 : ℝ)=2^4 by norm_num,Real.log_pow]
    norm_num at *
    linarith
  have hlog := Real.log_le_log (by norm_num : (0 : ℝ) < 16) hden
  have hnum : (0 : ℝ) < 16*k*d/δ := by positivity
  refine ⟨hl.trans hlog,Real.log_pos h4,?_,?_⟩
  · apply Real.log_le_log (by positivity)
    rw [le_div_iff₀ hδ]
    nlinarith
  · apply Real.log_le_log (by positivity)
    apply div_le_div_of_nonneg_right _ hδ.le
    nlinarith

lemma scalar_matrix_rate (L Λ t q z : ℝ) (hL : 0 < L) (hLL : L ≤ Λ)
    (ht : 1 ≤ t) (hΛ : 1 ≤ Λ) (hq : 0 < q) (hz : 0 ≤ z) (hzΛ : z ≤ Λ)
    (hquad : q^2*(3*t)=2*L) :
    L/q+3*q*t/2+2*√(2*t*z)+1 ≤ 10*√(t*Λ) := by
  have ht0 : 0 ≤ t := by linarith
  have hΛ0 : 0 ≤ Λ := by linarith
  have hs := Real.sq_sqrt (mul_nonneg ht0 hΛ0)
  have hs0 := Real.sqrt_nonneg (t*Λ)
  have hone : 1 ≤ √(t*Λ) := by nlinarith only [ht,hΛ,hs,hs0]
  have he : (3*q*t/2)^2=3*t*L/2 := by
    have hh := congrArg (fun a => a*(3*t/4)) hquad
    nlinarith only [hh]
  have hb : 3*q*t/2 ≤ 2*√(t*Λ) := by
    have hh := mul_le_mul_of_nonneg_left hLL ht0
    nlinarith only [he,hs,hs0,hh,hL,ht]
  have hf : L/q=3*q*t/2 := by
    apply (div_eq_iff hq.ne').mpr
    nlinarith only [hquad]
  have hn := Real.sq_sqrt (show 0 ≤ 2*t*z by positivity)
  have hnb : √(2*t*z) ≤ 2*√(t*Λ) := by
    have hh := mul_le_mul_of_nonneg_left hzΛ ht0
    nlinarith only [hn,hs,hs0,hh,Real.sqrt_nonneg (2*t*z)]
  rw [hf]
  linarith only [hb,hnb,hone,hs0]

lemma matrix_rate_bound (d k T : ℕ) [NeZero d] [NeZero k]
    (R r ω δ : ℝ) (hR : 0 < R) (hr : 0 < r) (hω : 0 < ω) (hδ : 0 < δ) (hδ1 : δ < 1)
    (hT : 1 ≤ T) :
    R*Real.log (4*d)/etaX d T r ω+3*R*etaX d T r ω*r^2*ω^2*T/2+
      2*R*r*ω*√(2*T*Real.log (3/δ))+R*r*ω ≤
      10*(R*r*ω*√(T*lamP k d δ)) := by
  obtain ⟨hΛ,hL,hLL,h3⟩ := log_lamP_bounds d k δ hδ hδ1
  have ht : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hη : 0 < etaX d T r ω := by unfold etaX; positivity
  have heta : (etaX d T r ω)^2*(r*ω)^2=2*Real.log (4*d)/(3*T) := by
    unfold etaX
    rw [mul_pow,_root_.one_div_pow,Real.sq_sqrt (by positivity)]
    field_simp [ne_of_gt hη,ne_of_gt hr,ne_of_gt hω]
    <;> ring
  have hquad : (etaX d T r ω*(r*ω))^2*(3*T)=2*Real.log (4*d) := by
    rw [mul_pow,heta]
    field_simp
  have hh := scalar_matrix_rate (Real.log (4*d)) (lamP k d δ) T
    (etaX d T r ω*(r*ω)) (Real.log (3/δ)) hL hLL ht hΛ (by positivity)
    (Real.log_nonneg (by rw [le_div_iff₀ hδ];linarith)) h3 hquad
  have hh' := mul_le_mul_of_nonneg_left hh (show 0 ≤ R*r*ω by positivity)
  have he : R*Real.log (4*d)/etaX d T r ω+3*R*etaX d T r ω*r^2*ω^2*T/2+
      2*R*r*ω*√(2*T*Real.log (3/δ))+R*r*ω =
      (R*r*ω)*(Real.log (4*d)/(etaX d T r ω*(r*ω))+3*(etaX d T r ω*(r*ω))*T/2+
        2*√(2*T*Real.log (3/δ))+1) := by
    field_simp [ne_of_gt hη,ne_of_gt hr,ne_of_gt hω]
    <;> ring
  rw [he]
  calc
    _ ≤ (R*r*ω)*(10*√(T*lamP k d δ)) := hh'
    _ = _ := by ring
lemma rounds_accuracy_bound (C a ε Λ CT : ℝ) (hC : 0 < C) (ha : 0 < a)
    (hε : 0 < ε) (hΛ : 0 < Λ) (hCT : C^2 ≤ CT) :
    let T := ⌈CT*(a/ε)^2*Λ⌉₊
    1 ≤ T ∧ C*a*√(Λ/T) ≤ ε := by
  let T := ⌈CT*(a/ε)^2*Λ⌉₊
  have hCT0 : 0 < CT := lt_of_lt_of_le (sq_pos_of_pos hC) hCT
  have hx : 0 < CT*(a/ε)^2*Λ := by positivity
  have htceil : CT*(a/ε)^2*Λ ≤ (T : ℝ) := Nat.le_ceil _
  have hTpos : 0 < (T : ℝ) := hx.trans_le htceil
  have hT1 : 1 ≤ T := by
    have hn : 0 < T := by exact_mod_cast hTpos
    omega
  refine ⟨hT1,?_⟩
  have hh : C^2*(a/ε)^2*Λ ≤ (T : ℝ) := by
    apply le_trans _ htceil
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCT (sq_nonneg _)) hΛ.le
  have hh' : C^2*a^2*Λ/ε^2 ≤ (T : ℝ) := by convert hh using 1 <;> ring
  rw [div_le_iff₀ (sq_pos_of_pos hε)] at hh'
  have he : (C*a*√(Λ/T))^2=C^2*a^2*Λ/T := by
    rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity)]
    ring
  have hb : (C*a*√(Λ/T))^2 ≤ ε^2 := by
    rw [he,div_le_iff₀ hTpos]
    nlinarith only [hh']
  nlinarith only [hb,hε]

end SparseSDP.TwoSided

open Matrix
namespace SparseSDP.TwoSided
lemma lamL_pos (d T : ℕ) (hd : 1 ≤ d) (hT : 1 ≤ T) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) :
    0 < lamL d T δ := by
  have ht : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hsq : 1 ≤ √(d : ℝ) := by simpa using Real.sqrt_le_sqrt hd'
  have ht2 : (1 : ℝ) ≤ (T : ℝ)^2 := by nlinarith only [ht]
  have hmul : 1 ≤ (T : ℝ)^2*√(d : ℝ) := one_le_mul_of_one_le_of_one_le ht2 hsq
  unfold lamL
  apply Real.log_pos
  rw [lt_div_iff₀ (show 0 < δ/3 by linarith)]
  nlinarith only [hmul,hδ1]

lemma kRound_bounds (P : Consts) (d T : ℕ) (hd : 1 ≤ d) (hT : 1 ≤ T)
    (r ω δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) (t : ℕ) :
    1 ≤ kRound P d T r ω δ t ∧ kRound P d T r ω δ t ≤ d := by
  have hL := lamL_pos d T hd hT δ hδ hδ1
  have hm : 0 < max (etaX d T r ω*r*ω*t) (lamL d T δ) := hL.trans_le (le_max_right _ _)
  have hpos : 0 < P.CL*√(lamL d T δ*max (etaX d T r ω*r*ω*t) (lamL d T δ)) :=
    mul_pos P.CL_pos (Real.sqrt_pos.mpr (mul_pos hL hm))
  unfold kRound
  exact ⟨le_min hd (Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hpos).ne'),min_le_left _ _⟩
end SparseSDP.TwoSided

open Matrix
namespace SparseSDP.TwoSided
noncomputable def runtimeBase (d k : ℕ) (γ δ : ℝ) : ℝ := 2+d+k+γ+1/δ

lemma runtime_log_bounds (d k : ℕ) [NeZero d] [NeZero k] (γ δ : ℝ)
    (hγ : 1 ≤ γ) (hδ : 0 < δ) (hδ1 : δ < 1) :
    1 ≤ polyL d k γ δ ∧ lamP k d δ ≤ 7*polyL d k γ δ ∧
      Real.log γ ≤ polyL d k γ δ ∧ Real.log (d : ℝ) ≤ polyL d k γ δ ∧
      -Real.log δ ≤ polyL d k γ δ := by
  let b := runtimeBase d k γ δ
  have hd : (1 : ℝ) ≤ d := by exact_mod_cast (NeZero.one_le : 1 ≤ d)
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast (NeZero.one_le : 1 ≤ k)
  have hinv : 0 < 1/δ := by positivity
  have hb : 4 ≤ b := by dsimp only [b,runtimeBase];linarith
  have hb0 : 0 < b := by linarith
  have hlog4 : 1 ≤ Real.log (4 : ℝ) := by
    rw [show (4 : ℝ)=2^2 by norm_num,Real.log_pow]
    have hh := Real.log_two_gt_d9
    norm_num at *
    linarith
  have hL : 1 ≤ Real.log b := hlog4.trans (Real.log_le_log (by norm_num) hb)
  have hg : γ ≤ b := by dsimp only [b,runtimeBase];linarith
  have hdb : (d : ℝ) ≤ b := by dsimp only [b,runtimeBase];linarith
  have hkb : (k : ℝ) ≤ b := by dsimp only [b,runtimeBase];linarith
  have hib : 1/δ ≤ b := by dsimp only [b,runtimeBase];linarith
  have h2 : Real.log 2 ≤ Real.log b := Real.log_le_log (by norm_num) (by linarith)
  have hdl := Real.log_le_log (show (0 : ℝ) < d by linarith) hdb
  have hkl := Real.log_le_log (show (0 : ℝ) < k by linarith) hkb
  have hil := Real.log_le_log hinv hib
  rw [Real.log_div one_ne_zero hδ.ne',Real.log_one,zero_sub] at hil
  have hΛ : lamP k d δ ≤ 7*Real.log b := by
    unfold lamP
    rw [Real.log_div (by positivity) hδ.ne',Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),show (16 : ℝ)=2^4 by norm_num,Real.log_pow]
    norm_num at *
    linarith only [h2,hdl,hkl,hil]
  exact ⟨hL,hΛ,Real.log_le_log (by linarith) hg,hdl,hil⟩

lemma rounds_parameter_bound (P : Consts) (d k : ℕ) [NeZero d] [NeZero k] (γ δ : ℝ)
    (hγ : 1 ≤ γ) (hδ : 0 < δ) (hδ1 : δ < 1) :
    let T := ⌈P.CT*γ^2*lamP k d δ⌉₊
    1 ≤ T ∧ (T : ℝ) ≤ (7*P.CT+1)*γ^2*polyL d k γ δ := by
  obtain ⟨hL,hΛ,_,_,_⟩ := runtime_log_bounds d k γ δ hγ hδ hδ1
  have hΛ0 : 0 < lamP k d δ := lt_of_lt_of_le (by norm_num) (log_lamP_bounds d k δ hδ hδ1).1
  have hγ0 : 0 < γ := by linarith
  have hCT := P.CT_pos
  have hpos : 0 < P.CT*γ^2*lamP k d δ := by positivity
  have hT : 1 ≤ ⌈P.CT*γ^2*lamP k d δ⌉₊ := (Nat.ceil_pos.mpr hpos)
  have hceil := Nat.ceil_lt_add_one hpos.le
  have hg2 : (1 : ℝ) ≤ γ^2 := by nlinarith only [hγ]
  have hprod : 1 ≤ γ^2*polyL d k γ δ := one_le_mul_of_one_le_of_one_le hg2 hL
  have hh := mul_le_mul_of_nonneg_left hΛ (show 0 ≤ P.CT*γ^2 by positivity)
  refine ⟨hT,?_⟩
  nlinarith only [hceil,hh,hprod]

lemma alg7Hyp_c_nonneg {d k : ℕ} [NeZero d] [NeZero k] (M : Fin k → Mat d) (acc : RowAccess d k)
    (s : ℕ) (c ω R r δ : ℝ) (hyp : Alg7Hyp M acc s c ω R r δ) : 0 ≤ c := by
  have hh := hyp.spec (0 : Fin k) (0 : Fin d) (fun _ => (0,0)) 0 0
  have hcs : 0 ≤ c*s := (Nat.cast_nonneg _).trans hh.2.1
  have hs : (0 : ℝ) < s := by exact_mod_cast hyp.s_pos
  by_contra hn
  have hneg := mul_neg_of_neg_of_pos (lt_of_not_ge hn) hs
  linarith
lemma lamL_parameter_bound (d k T : ℕ) [NeZero d] [NeZero k] (γ δ A : ℝ)
    (hγ : 1 ≤ γ) (hδ : 0 < δ) (hδ1 : δ < 1) (hA : 1 ≤ A) (hT : 1 ≤ T)
    (hbound : (T : ℝ) ≤ A*γ^2*polyL d k γ δ) :
    lamL d T δ ≤ (2*A+20)*polyL d k γ δ := by
  obtain ⟨hL,hΛ,hg,hdlog,hinv⟩ := runtime_log_bounds d k γ δ hγ hδ hδ1
  have hLpos : 0 < polyL d k γ δ := lt_of_lt_of_le (by norm_num) hL
  have hApos : 0 < A := lt_of_lt_of_le (by norm_num) hA
  have hγpos : 0 < γ := lt_of_lt_of_le (by norm_num) hγ
  have ht : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have htpos : (0 : ℝ) < T := lt_of_lt_of_le (by norm_num) ht
  have hd : (1 : ℝ) ≤ d := by exact_mod_cast (NeZero.one_le : 1 ≤ d)
  have hdpos : (0 : ℝ) < d := lt_of_lt_of_le (by norm_num) hd
  have hlogT := Real.log_le_log htpos hbound
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),Real.log_pow] at hlogT
  have hlogA := Real.log_le_self hApos.le
  have hlogL := Real.log_le_self hLpos.le
  have hAL := mul_le_mul_of_nonneg_left hL hApos.le
  have htlog : Real.log (T : ℝ) ≤ (A+3)*polyL d k γ δ := by
    norm_num at hlogT
    nlinarith only [hlogT,hlogA,hlogL,hg,hAL]
  have hsqrtpos : 0 < √(d : ℝ) := Real.sqrt_pos.mpr hdpos
  have hsqrtd : √(d : ℝ) ≤ d := Real.sqrt_le_self_iff.mpr (Or.inr hd)
  have hsqrtlog : Real.log (√(d : ℝ)) ≤ polyL d k γ δ :=
    (Real.log_le_log hsqrtpos hsqrtd).trans hdlog
  have h4 := Real.log_le_self (by norm_num : (0 : ℝ) ≤ 4)
  have h3 := Real.log_le_self (by norm_num : (0 : ℝ) ≤ 3)
  unfold lamL
  rw [Real.log_div (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_div hδ.ne' (by norm_num)]
  norm_num
  nlinarith only [htlog,hsqrtlog,hinv,h3,h4,hL]

end SparseSDP.TwoSided

open Matrix
namespace SparseSDP.TwoSided
noncomputable def runtimeA (P : Consts) : ℝ := 7*P.CT+1
noncomputable def runtimeB (P : Consts) : ℝ := 2*runtimeA P+20
noncomputable def runtimeV (P : Consts) : ℝ := runtimeA P+runtimeB P+20
noncomputable def runtimeD (P : Consts) : ℝ := P.CL*(runtimeB P+runtimeV P+1)+1

lemma etaX_horizon_bound (d T t : ℕ) (r ω γ A L : ℝ) (hr : 0 < r) (hω : 0 < ω)
    (hγ : 1 ≤ γ) (hA : 1 ≤ A) (hL : 1 ≤ L) (hT : 1 ≤ T) (ht : t ≤ T)
    (hlog : 0 < Real.log (4*d)) (hlogL : Real.log (4*d) ≤ 7*L) (hTb : (T : ℝ) ≤ A*γ^2*L) :
    etaX d T r ω*r*ω*t ≤ (A+10)*γ*L := by
  have hApos : 0 < A := lt_of_lt_of_le (by norm_num) hA
  have hγpos : 0 < γ := lt_of_lt_of_le (by norm_num) hγ
  have hLpos : 0 < L := lt_of_lt_of_le (by norm_num) hL
  have hTr : (0 : ℝ) < T := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hT)
  have ht' : (t : ℝ) ≤ T := by exact_mod_cast ht
  have he : etaX d T r ω*r*ω=√(2*Real.log (4*d)/(3*T)) := by
    unfold etaX
    field_simp [hr.ne',hω.ne']
  rw [he]
  have hroot0 : 0 ≤ √(2*Real.log (4*d)/(3*T)) := Real.sqrt_nonneg _
  apply le_trans (mul_le_mul_of_nonneg_left ht' hroot0)
  have hs : (√(2*Real.log (4*d)/(3*T))*(T : ℝ))^2=2*T*Real.log (4*d)/3 := by
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    field_simp
    <;> ring
  have hp := mul_le_mul hTb hlogL hlog.le (show 0 ≤ A*γ^2*L by positivity)
  have hcoeff : 14*A/3 ≤ (A+10)^2 := by nlinarith only [hA,sq_nonneg A]
  have hcoeff' := mul_le_mul_of_nonneg_right hcoeff (show 0 ≤ γ^2*L^2 by positivity)
  have hsquare : (√(2*Real.log (4*d)/(3*T))*(T : ℝ))^2 ≤ ((A+10)*γ*L)^2 := by
    nlinarith only [hs,hp,hcoeff']
  have hn : 0 ≤ (A+10)*γ*L := by positivity
  nlinarith only [hsquare,hn]

lemma runtime_constants_pos (P : Consts) :
    1 ≤ runtimeA P ∧ 1 ≤ runtimeB P ∧ 1 ≤ runtimeV P ∧ 1 ≤ runtimeD P := by
  have hCT := P.CT_pos
  have hCL := P.CL_pos
  have hA : 1 ≤ runtimeA P := by unfold runtimeA;linarith
  have hB : 1 ≤ runtimeB P := by unfold runtimeB;linarith
  have hV : 1 ≤ runtimeV P := by unfold runtimeV;linarith
  refine ⟨hA,hB,hV,?_⟩
  unfold runtimeD
  have hC : 0 < runtimeB P+runtimeV P+1 := by linarith
  nlinarith only [mul_pos hCL hC]

lemma kRound_parameter_bound (P : Consts) (d k : ℕ) [NeZero d] [NeZero k] (r ω γ δ : ℝ)
    (hr : 0 < r) (hω : 0 < ω) (hγ : 1 ≤ γ) (hδ : 0 < δ) (hδ1 : δ < 1) :
    let T := ⌈P.CT*γ^2*lamP k d δ⌉₊
    ∀ t≤T,(kRound P d T r ω δ t : ℝ) ≤ runtimeD P*√γ*polyL d k γ δ := by
  let T := ⌈P.CT*γ^2*lamP k d δ⌉₊
  let L := polyL d k γ δ
  obtain ⟨hT,hTb⟩ := rounds_parameter_bound P d k γ δ hγ hδ hδ1
  obtain ⟨hL,hΛ,_,_,_⟩ := runtime_log_bounds d k γ δ hγ hδ hδ1
  obtain ⟨hA,hB,hV,hD⟩ := runtime_constants_pos P
  have hγ0 : 0 < γ := lt_of_lt_of_le (by norm_num) hγ
  have hL0 : 0 < L := lt_of_lt_of_le (by norm_num) hL
  have hA0 : 0 < runtimeA P := lt_of_lt_of_le (by norm_num) hA
  have hB0 : 0 < runtimeB P := lt_of_lt_of_le (by norm_num) hB
  have hV0 : 0 < runtimeV P := lt_of_lt_of_le (by norm_num) hV
  have hLL : lamL d T δ ≤ runtimeB P*L :=
    lamL_parameter_bound d k T γ δ (runtimeA P) hγ hδ hδ1 hA hT hTb
  have hLL0 := lamL_pos d T NeZero.one_le hT δ hδ hδ1
  have hCL := P.CL_pos
  change ∀ t≤T,(kRound P d T r ω δ t : ℝ) ≤ runtimeD P*√γ*L
  intro t ht
  have hlog := (log_lamP_bounds d k δ hδ hδ1).2.1
  have hlogL := (log_lamP_bounds d k δ hδ hδ1).2.2.1.trans hΛ
  have harg := etaX_horizon_bound d T t r ω γ (runtimeA P) L hr hω hγ hA hL hT ht hlog hlogL hTb
  have hVA : runtimeA P+10 ≤ runtimeV P := by unfold runtimeV;linarith
  have hVB : runtimeB P ≤ runtimeV P := by unfold runtimeV;linarith
  have harg' : etaX d T r ω*r*ω*t ≤ runtimeV P*γ*L :=
    harg.trans (by nlinarith only [mul_le_mul_of_nonneg_right hVA (show 0 ≤ γ*L by positivity)])
  have hL' : lamL d T δ ≤ runtimeV P*γ*L := by
    have hh := mul_le_mul_of_nonneg_left hγ (show 0 ≤ runtimeB P*L by positivity)
    have hh' := mul_le_mul_of_nonneg_right hVB (show 0 ≤ γ*L by positivity)
    nlinarith only [hLL,hh,hh']
  have hmax : max (etaX d T r ω*r*ω*t) (lamL d T δ) ≤ runtimeV P*γ*L := max_le harg' hL'
  have hm0 : 0 ≤ max (etaX d T r ω*r*ω*t) (lamL d T δ) := hLL0.le.trans (le_max_right _ _)
  have hp := mul_le_mul hLL hmax hm0 (show 0 ≤ runtimeB P*L by positivity)
  let C := runtimeB P+runtimeV P+1
  have hC0 : 0 < C := by dsimp only [C];positivity
  have hcoeff : runtimeB P*runtimeV P ≤ C^2 := by
    dsimp only [C]
    nlinarith only [hB0,hV0,sq_nonneg (runtimeB P),sq_nonneg (runtimeV P),mul_pos hB0 hV0]
  have hcoeff' := mul_le_mul_of_nonneg_right hcoeff (show 0 ≤ γ*L^2 by positivity)
  have hs : (√(lamL d T δ*max (etaX d T r ω*r*ω*t) (lamL d T δ)))^2=
      lamL d T δ*max (etaX d T r ω*r*ω*t) (lamL d T δ) := Real.sq_sqrt (mul_nonneg hLL0.le hm0)
  have hsg := Real.sq_sqrt hγ0.le
  have he : (C*√γ*L)^2=C^2*γ*L^2 := by rw [mul_pow,mul_pow,hsg]
  have hsbound : √(lamL d T δ*max (etaX d T r ω*r*ω*t) (lamL d T δ)) ≤ C*√γ*L := by
    have hsq : (√(lamL d T δ*max (etaX d T r ω*r*ω*t) (lamL d T δ)))^2 ≤ (C*√γ*L)^2 := by
      rw [he]
      nlinarith only [hs,hp,hcoeff']
    have hn : 0 ≤ C*√γ*L := by positivity
    nlinarith only [hsq,hn]
  have hbase : 1 ≤ √γ*L := one_le_mul_of_one_le_of_one_le (by simpa using Real.sqrt_le_sqrt hγ) hL
  have hceil := Nat.ceil_lt_add_one (show 0 ≤ P.CL*√(lamL d T δ*max (etaX d T r ω*r*ω*t) (lamL d T δ)) by positivity)
  have hmin : (kRound P d T r ω δ t : ℝ) ≤
      ⌈P.CL*√(lamL d T δ*max (etaX d T r ω*r*ω*t) (lamL d T δ))⌉₊ := by
    exact_mod_cast (min_le_right d _)
  have hmul := mul_le_mul_of_nonneg_left hsbound hCL.le
  change (kRound P d T r ω δ t : ℝ) ≤ (P.CL*C+1)*√γ*L
  nlinarith only [hceil,hmin,hmul,hbase]
end SparseSDP.TwoSided

namespace SparseSDP.TwoSided
lemma min_scaling_bound (t a b C : ℝ) (hC : 1 ≤ C) (hb : 0 ≤ b) (ht : t ≤ C*a) :
    min t b ≤ C*min a b := by
  by_cases hab : a ≤ b
  · rw [min_eq_left hab]
    exact (min_le_left t b).trans ht
  · rw [min_eq_right (le_of_not_ge hab)]
    exact (min_le_right t b).trans (by nlinarith only [mul_le_mul_of_nonneg_right hC hb])

lemma gamma_pow_sqrt (γ : ℝ) (hγ : 0 < γ) : γ^2*√γ=γ^(5/2 : ℝ) := by
  rw [Real.sqrt_eq_rpow,← Real.rpow_natCast γ 2,← Real.rpow_add hγ]
  norm_num

lemma runtime_scaling_bound (γ L A D t x b y : ℝ) (hγ : 1 ≤ γ) (hL : 1 ≤ L)
    (hA : 1 ≤ A) (hD : 1 ≤ D) (ht0 : 0 ≤ t) (hx0 : 0 ≤ x) (hb0 : 0 ≤ b) (hy0 : 0 ≤ y)
    (ht : t ≤ A*γ^2*L) :
    t*(D*√γ*L*(x*min t b)+y) ≤
      (A^2*D+A+1)*(x*min (γ^2) b*γ^(5/2 : ℝ)+y*γ^2)*L^3 := by
  have hγ0 : 0 < γ := lt_of_lt_of_le (by norm_num) hγ
  have hL0 : 0 ≤ L := by linarith
  have hA0 : 0 ≤ A := by linarith
  have hD0 : 0 ≤ D := by linarith
  have hAL : 1 ≤ A*L := one_le_mul_of_one_le_of_one_le hA hL
  have hmin := min_scaling_bound t (γ^2) b (A*L) hAL hb0 (by nlinarith only [ht])
  have hX := mul_le_mul_of_nonneg_left hmin hx0
  have hX' := mul_le_mul_of_nonneg_left hX (show 0 ≤ D*√γ*L by positivity)
  have hfirst : t*(D*√γ*L*(x*min t b)) ≤ A^2*D*(x*min (γ^2) b)*γ^(5/2 : ℝ)*L^3 := by
    calc
      _ ≤ (A*γ^2*L)*(D*√γ*L*(x*(A*L*min (γ^2) b))) :=
        mul_le_mul ht hX' (by positivity) (by positivity)
      _ = _ := by rw [← gamma_pow_sqrt γ hγ0];ring
  have hL2 : 1 ≤ L^2 := by nlinarith only [hL]
  have hLc : L ≤ L^3 := by nlinarith only [mul_le_mul_of_nonneg_left hL2 hL0]
  have hsecond : t*y ≤ A*(y*γ^2)*L^3 := by
    have hh := mul_le_mul_of_nonneg_right ht hy0
    have hh' := mul_le_mul_of_nonneg_left hLc (show 0 ≤ A*y*γ^2 by positivity)
    nlinarith only [hh,hh']
  have hu0 : 0 ≤ x*min (γ^2) b*γ^(5/2 : ℝ) := by positivity
  have hv0 : 0 ≤ y*γ^2 := by positivity
  have hcoef : A^2*D*(x*min (γ^2) b*γ^(5/2 : ℝ))+A*(y*γ^2) ≤
      (A^2*D+A+1)*(x*min (γ^2) b*γ^(5/2 : ℝ)+y*γ^2) := by
    nlinarith only [hu0,hv0,mul_nonneg (show 0 ≤ A^2*D by positivity) hv0,mul_nonneg hA0 hu0]
  have hfinal := mul_le_mul_of_nonneg_right hcoef (show 0 ≤ L^3 by positivity)
  nlinarith only [hfirst,hsecond,hfinal]
end SparseSDP.TwoSided

open Matrix SparseSDP.TwoSided
theorem solution (P : SparseSDP.TwoSided.Consts) (c : ℝ) :
    ∃ (C : ℝ) (κ : ℕ), 0 < C ∧
    ∀ {d k : ℕ} [NeZero d] [NeZero k]
      (M : Fin k → SparseSDP.TwoSided.Mat d) (acc : SparseSDP.TwoSided.RowAccess d k)
      (s : ℕ) (ω R r ε δ : ℝ), SparseSDP.TwoSided.Alg7Hyp M acc s c ω R r δ →
      0 < ε → ε ≤ R * r * ω → ∀ tape : SparseSDP.TwoSided.Tape,
      (SparseSDP.TwoSided.runCost
        (SparseSDP.TwoSided.alg7 P acc s ω R r
          ⌈P.CT * (R * r * ω / ε) ^ 2 * SparseSDP.TwoSided.lamP k d δ⌉₊ δ) tape : ℝ) ≤
        C * ((d : ℝ) * s * min ((R * r * ω / ε) ^ 2) (min (k : ℝ) ((d : ℝ) / s)) *
              (R * r * ω / ε) ^ (5 / 2 : ℝ) +
            ((d : ℝ) + k * s) * (R * r * ω / ε) ^ 2) *
          SparseSDP.TwoSided.polyL d k (R * r * ω / ε) δ ^ κ  := by
  obtain ⟨hA,hB,hV,hD⟩ := runtime_constants_pos P
  have hApos : 0 < runtimeA P := lt_of_lt_of_le (by norm_num) hA
  have hDpos : 0 < runtimeD P := lt_of_lt_of_le (by norm_num) hD
  refine ⟨2000*(max c 0+1)*((runtimeA P)^2*runtimeD P+runtimeA P+1),3,by positivity,?_⟩
  intro d k _ _ M acc s ω R r ε δ hyp hε hεa tape
  let γ := R*r*ω/ε
  let L := polyL d k γ δ
  let T := ⌈P.CT*γ^2*lamP k d δ⌉₊
  let Q := runtimeD P*√γ*L
  have hγ : 1 ≤ γ := by
    dsimp only [γ]
    rw [le_div_iff₀ hε,one_mul]
    exact hεa
  have hc : 0 ≤ c := alg7Hyp_c_nonneg M acc s c ω R r δ hyp
  have hL : 1 ≤ L := (runtime_log_bounds d k γ δ hγ hyp.δ_pos hyp.δ_lt).1
  have hT := rounds_parameter_bound P d k γ δ hγ hyp.δ_pos hyp.δ_lt
  have hqt := kRound_parameter_bound P d k r ω γ δ hyp.r_pos hyp.ω_pos hγ hyp.δ_pos hyp.δ_lt
  have hqQ : ∀ idx<T,(kRound P d T r ω δ (idx+1) : ℝ) ≤ Q := by
    intro idx hi
    exact hqt (idx+1) (by omega)
  have hraw := alg7_round_cost P M acc s c ω R r δ T hyp hT.1 Q hqQ tape 0 0
  have hscale := runtime_scaling_bound γ L (runtimeA P) (runtimeD P) T ((d : ℝ)*s)
    (min (k : ℝ) ((d : ℝ)/s)) ((d : ℝ)+k*s) hγ hL hA hD
    (by positivity) (by positivity) (by positivity) (by positivity) hT.2
  have hmul := mul_le_mul_of_nonneg_left hscale (show 0 ≤ 2000*(c+1) by positivity)
  rw [max_eq_left hc]
  change (((alg7 P acc s ω R r T δ).exec tape 0 0).2 : ℝ) ≤
    2000*(c+1)*((runtimeA P)^2*runtimeD P+runtimeA P+1)*
      ((d : ℝ)*s*min (γ^2) (min (k : ℝ) ((d : ℝ)/s))*γ^(5/2 : ℝ)+
        ((d : ℝ)+k*s)*γ^2)*L^3
  dsimp only [Q] at hraw
  nlinarith only [hraw,hmul]

