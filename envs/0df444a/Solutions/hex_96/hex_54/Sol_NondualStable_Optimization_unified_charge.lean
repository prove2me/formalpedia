-- Prove2me | solution 1 for NondualStable.Optimization.unified_charge
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T14:22:35.545226+00:00
-- url     : https://prove2.me/submissions/cc74cb6a-0231-4e01-9862-670bdb400014

import Definitions.hex_47.hex_85.Def_NSP_U6

open MeasureTheory ProbabilityTheory
open scoped ENNReal
open NondualStable.Optimization

namespace UCBridge

open NSI
open scoped Pointwise

variable {d : ℕ}

noncomputable def mkP (a b : ℝ) (d H : ℕ) : SP where
  a := a
  b := b
  s := 1 + 1 / L d
  R1 := (H : ℝ) ^ (1 - 1 / a)
  Rb := (H : ℝ) ^ (1 / b - 1 / a)
  mu := ((H : ℝ) ^ (1 / b - 1 / a)) ^ 2 / ((H : ℝ) ^ (1 - 1 / a)) ^ 2
  eta := ((H : ℝ) ^ (1 / b - 1 / a)) ^ 2 / ((H : ℝ) ^ (1 - 1 / a) * Real.sqrt (L d))
  rho := 0
  M := 0
  step := 0
  K := 0
  sig := 0
  thr := (H : ℝ) ^ (-(1 / a))

theorem mkP_lift {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) (hb2 : b ≤ 2) (hb1 : 1 < b) (H : ℕ) :
    LiftOK (mkP a b d H) d H :=
  ⟨ha, hab, hb2, hb1, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem recip_eq {r : ℝ≥0∞} (_hr : r ≠ ⊤) : recip r = 1 / r.toReal := by
  unfold recip; rw [ENNReal.toReal_inv, one_div]

theorem tail_ne_top (q : ℝ≥0∞) : tailExponent q ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofNat_ne_top (min_le_right q 2)

theorem tail_gt_one {q : ℝ≥0∞} (hq : 1 < q) : 1 < (tailExponent q).toReal := by
  have h : (1 : ℝ≥0∞) < tailExponent q := lt_min hq (by norm_num)
  have := (ENNReal.toReal_lt_toReal ENNReal.one_ne_top (tail_ne_top q)).2 h
  simpa using this

theorem tail_le_two (q : ℝ≥0∞) : (tailExponent q).toReal ≤ 2 := by
  have := (ENNReal.toReal_le_toReal (tail_ne_top q) ENNReal.ofNat_ne_top).2
    (min_le_right q 2)
  simpa using this

theorem mem_scale {R : ℝ} (hR : 0 < R) (A : Set (Vec d)) (x : Vec d) :
    x ∈ R⁻¹ • A ↔ R • x ∈ A := by
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ (inv_ne_zero hR.ne'), inv_inv]

section corr

variable {p q : ℝ≥0∞} {a b : ℝ} {H : ℕ} {R : ℝ}

structure BD (p q : ℝ≥0∞) (a b : ℝ) (d H : ℕ) (R : ℝ) : Prop where
  hp : ENNReal.ofReal a = p
  hqb : ENNReal.ofReal b = tailExponent q
  ha : 1 ≤ a
  hab : a ≤ b
  hb2 : b ≤ 2
  hb1 : 1 < b
  hra : recip p = 1 / a
  hrb : recip (tailExponent q) = 1 / b
  hR : 0 < R
  hH : 1 ≤ H

theorem radius1 (B : BD p q a b d H R) : radius p 1 R H = R * (mkP a b d H).R1 := by
  unfold radius
  rw [B.hra, recip_eq ENNReal.one_ne_top]
  simp [mkP]

theorem radiusb (B : BD p q a b d H R) :
    radius p (tailExponent q) R H = R * (mkP a b d H).Rb := by
  unfold radius
  rw [B.hra, B.hrb]
  rfl

theorem mu_eq (B : BD p q a b d H R) : mu p q R H = (mkP a b d H).mu := by
  unfold mu
  rw [radius1 B, radiusb B]
  have hR := B.hR.ne'
  simp only [mkP]
  field_simp

theorem eta_eq (B : BD p q a b d H R) : eta p q d R H = R * (mkP a b d H).eta := by
  unfold eta
  rw [radius1 B, radiusb B]
  have hR := B.hR.ne'
  simp only [mkP]
  field_simp

theorem lp_b (B : BD p q a b d H R) (x : Vec d) :
    lpNorm (tailExponent q) x = nrm (mkP a b d H).b x := by
  rw [← B.hqb, ← nrm_eq_lpNorm (by linarith [B.hb1])]; rfl

theorem lp_1 (x : Vec d) : lpNorm 1 x = nrm 1 x := by
  rw [nrm_eq_lpNorm le_rfl]; simp

theorem lp_s (H : ℕ) (a b : ℝ) (x : Vec d) :
    lpNorm (headExponent d) x = nrm (mkP a b d H).s x := by
  have h : 1 ≤ (mkP a b d H).s := by
    simp only [mkP]
    have : 0 ≤ 1 / L d := by have := NSI.MOV.L_pos d; positivity
    linarith
  rw [nrm_eq_lpNorm h]; rfl

theorem lp_p (B : BD p q a b d H R) (x : Vec d) : lpNorm p x = nrm a x := by
  rw [← B.hp, nrm_eq_lpNorm B.ha]

theorem lift_iff (B : BD p q a b d H R) (K : Set (Vec d)) (w : Vec d × Vec d) :
    R • w ∈ lift p q R H K ↔ w ∈ liftK (mkP a b d H) (R⁻¹ • K) := by
  have hR := B.hR
  unfold lift liftK
  simp only [Set.mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd]
  rw [mem_scale hR, lp_1, lp_b B, radius1 B, radiusb B, smul_add,
    nrm_smul (by norm_num), nrm_smul (by show (0:ℝ) < b; linarith [B.hb1]), abs_of_pos hR]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, le_of_mul_le_mul_left h2 hR, le_of_mul_le_mul_left h3 hR⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, mul_le_mul_of_nonneg_left h2 hR.le, mul_le_mul_of_nonneg_left h3 hR.le⟩

theorem dot_eq (g u : Vec d) : dotProduct g u = dotV g u := rfl

theorem pot_eq (B : BD p q a b d H R) (g : Vec d) (w : Vec d × Vec d) :
    potential p q R H g (R • w) = R ^ 2 * Fobj (mkP a b d H) g w.1 w.2 := by
  unfold potential Fobj
  simp only [Prod.smul_fst, Prod.smul_snd]
  rw [lp_b B, lp_s H a b, mu_eq B, eta_eq B, nrm_smul (by show (0:ℝ) < b; linarith [B.hb1]),
    nrm_smul (by simp only [mkP]; have := NSI.MOV.L_pos d; positivity), dotProduct_smul,
    dot_eq, abs_of_pos B.hR]
  simp only [smul_eq_mul]
  ring

theorem opt_iff (B : BD p q a b d H R) (K : Set (Vec d)) (g : Vec d) (w : Vec d × Vec d) :
    Optimizer p q R H K g (R • w) ↔ IsOpt (mkP a b d H) (R⁻¹ • K) g w := by
  have hR := B.hR
  have hR2 : 0 < R ^ 2 := by positivity
  unfold Optimizer IsOpt
  rw [lift_iff B]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun w' hw' => ?_⟩
    have := h2 (R • w') ((lift_iff B K w').2 hw')
    rw [pot_eq B, pot_eq B] at this
    exact le_of_mul_le_mul_left this hR2
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun w' hw' => ?_⟩
    have e : w' = R • (R⁻¹ • w') := (smul_inv_smul₀ hR.ne' w').symm
    rw [e] at hw' ⊢
    have := h2 _ ((lift_iff B K _).1 hw')
    rw [pot_eq B, pot_eq B]
    exact mul_le_mul_of_nonneg_left this hR2.le

theorem opt_iff' (B : BD p q a b d H R) (K : Set (Vec d)) (g : Vec d) (w : Vec d × Vec d) :
    Optimizer p q R H K g w ↔ IsOpt (mkP a b d H) (R⁻¹ • K) g (R⁻¹ • w) := by
  rw [← opt_iff B, smul_inv_smul₀ B.hR.ne']

variable (B : BD p q a b d H R) {K : Set (Vec d)}
  (hPG : NSI.MOV.PG (mkP a b d H)) (hKG : NSI.MOV.KG (mkP a b d H) (R⁻¹ • K))
include B hPG hKG

theorem uniq (g : Vec d) (w : Vec d × Vec d) (hw : Optimizer p q R H K g w) :
    w = R • wstar (mkP a b d H) (R⁻¹ • K) g := by
  obtain ⟨ha, hb1, hb2, hs1, hs2, hmu, -⟩ := hPG
  have h := (wstar_spec _ ha hb1 hb2 hs1 hs2 hmu _ hKG.1 hKG.2.1 hKG.2.2).2.1 g _
    ((opt_iff' B K g w).1 hw)
  rw [← h, smul_inv_smul₀ B.hR.ne']

theorem optimizer_eq (g : Vec d) :
    optimizer p q R H K g = R • wstar (mkP a b d H) (R⁻¹ • K) g := by
  have hex : ∃ w, Optimizer p q R H K g w :=
    ⟨_, (opt_iff B K g _).2 (NSI.MOV.ws_opt hPG hKG g)⟩
  have : optimizer p q R H K g = Classical.choose hex := by
    unfold optimizer; simp only [dif_pos hex]
  rw [this]
  exact uniq B hPG hKG g _ (Classical.choose_spec hex)

theorem sample_eq (g : Vec d) :
    sample p q R H K g = R • xstar (mkP a b d H) (R⁻¹ • K) g := by
  unfold sample xstar
  rw [optimizer_eq B hPG hKG, Prod.smul_fst, Prod.smul_snd, smul_add]

omit B in
theorem xstar_int : Integrable (xstar (mkP a b d H) (R⁻¹ • K)) (gaussian d) :=
  (NSI.MOV.u_int hPG hKG).add (NSI.MOV.v_int hPG hKG)

theorem center_eq : center p q R H K = R • cK (mkP a b d H) (R⁻¹ • K) := by
  unfold center cK
  simp_rw [sample_eq B hPG hKG]
  exact integral_smul R _

theorem cwd : CenterWellDefined p q R H K := by
  have hR := B.hR
  refine ⟨⟨_, (opt_iff B K 0 _).2 (NSI.MOV.ws_opt hPG hKG 0) |>.1⟩, fun g => ⟨_,
    (opt_iff B K g _).2 (NSI.MOV.ws_opt hPG hKG g), fun w hw => uniq B hPG hKG g w hw⟩,
    ?_, ?_, ?_⟩
  · have : optimizer p q R H K = fun g => R • wstar (mkP a b d H) (R⁻¹ • K) g :=
      funext (optimizer_eq B hPG hKG)
    rw [this]
    exact ((NSI.MOV.ws_cont hPG hKG).const_smul R).measurable
  · have : sample p q R H K = fun g => R • xstar (mkP a b d H) (R⁻¹ • K) g :=
      funext (sample_eq B hPG hKG)
    rw [this]
    exact (xstar_int hPG hKG).smul R
  · rw [center_eq B hPG hKG, ← mem_scale hR]
    unfold cK
    exact hKG.2.1.integral_mem hKG.1.isClosed
      (ae_of_all _ fun g => (NSI.MOV.ws_opt hPG hKG g).1.1) (xstar_int hPG hKG)

end corr


section sharp

variable {d : ℕ}

theorem half_conv {r : ℝ} (hr1 : 1 < r) (hr2 : r ≤ 2) (x y : Vec d) {l : ℝ} (hl0 : 0 ≤ l)
    (hl1 : l ≤ 1) :
    nrm r ((1 - l) • x + l • y) ^ 2 / 2 + (r - 1) / 2 * (l * (1 - l)) * nrm r (y - x) ^ 2 ≤
      (1 - l) * (nrm r x ^ 2 / 2) + l * (nrm r y ^ 2 / 2) := by
  set z : Vec d := (1 - l) • x + l • y with hz
  have h1 := halfsq_strong hr1 hr2 z x
  have h2 := halfsq_strong hr1 hr2 z y
  have e1 : x - z = (-l) • (y - x) := by
    ext i; simp only [hz, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]; ring
  have e2 : y - z = (1 - l) • (y - x) := by
    ext i; simp only [hz, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]; ring
  rw [e1, NSI.MOV.dotV_smul_right, nrm_smul (by linarith), abs_neg, abs_of_nonneg hl0] at h1
  rw [e2, NSI.MOV.dotV_smul_right, nrm_smul (by linarith), abs_of_nonneg (by linarith)] at h2
  have m1 := mul_le_mul_of_nonneg_left h1 (by linarith : (0:ℝ) ≤ 1 - l)
  have m2 := mul_le_mul_of_nonneg_left h2 hl0
  nlinarith [m1, m2]

theorem liftK_conv (P : SP) (hb1 : 1 < P.b) (K : Set (Vec d)) (hKc : Convex ℝ K)
    {w w' : Vec d × Vec d} (hw : w ∈ liftK P K) (hw' : w' ∈ liftK P K) {l : ℝ} (hl0 : 0 ≤ l)
    (hl1 : l ≤ 1) :
    ((1 - l) • w.1 + l • w'.1, (1 - l) • w.2 + l • w'.2) ∈ liftK P K := by
  obtain ⟨hK, h1, hb⟩ := hw
  obtain ⟨hK', h1', hb'⟩ := hw'
  have hl1' : 0 ≤ 1 - l := by linarith
  refine ⟨?_, ?_, ?_⟩
  · have := hKc hK hK' hl1' hl0 (by ring)
    convert this using 1
    simp only [smul_add]
    abel
  · have := (nrm_convex (d := d) (le_refl (1 : ℝ))).2 (Set.mem_univ w.1) (Set.mem_univ w'.1)
      hl1' hl0 (by ring)
    simp only [smul_eq_mul] at this
    show nrm 1 ((1 - l) • w.1 + l • w'.1) ≤ P.R1
    nlinarith
  · have := (nrm_convex (d := d) hb1.le).2 (Set.mem_univ w.2) (Set.mem_univ w'.2)
      hl1' hl0 (by ring)
    simp only [smul_eq_mul] at this
    show nrm P.b ((1 - l) • w.2 + l • w'.2) ≤ P.Rb
    nlinarith

theorem sharp_gap {P : SP} (hP : NSI.MOV.PG P) {K K' : Set (Vec d)} (hK : NSI.MOV.KG P K)
    (hK' : NSI.MOV.KG P K') (hsub : K' ⊆ K) (g : Vec d) :
    (P.b - 1) / 2 * nrm P.b ((wstar P K' g).2 - (wstar P K g).2) ^ 2 +
        P.mu * (P.s - 1) / 2 * nrm P.s ((wstar P K' g).1 - (wstar P K g).1) ^ 2
      ≤ NSI.MOV.mval P K' g - NSI.MOV.mval P K g := by
  obtain ⟨_, hb1, hb2, hs1, hs2, hmu, -⟩ := id hP
  set w := wstar P K g
  set w' := wstar P K' g
  have hw := NSI.MOV.ws_opt hP hK g
  have hw' : w' ∈ liftK P K := NSI.MOV.liftK_mono P hsub (NSI.MOV.ws_opt hP hK' g).1
  set D := (P.b - 1) / 2 * nrm P.b (w'.2 - w.2) ^ 2 +
        P.mu * (P.s - 1) / 2 * nrm P.s (w'.1 - w.1) ^ 2 with hD
  set Δ := NSI.MOV.mval P K' g - NSI.MOV.mval P K g with hΔ
  have hDe : Δ = Fobj P g w'.1 w'.2 - Fobj P g w.1 w.2 := rfl
  have key : ∀ l : ℝ, 0 < l → l ≤ 1 → (1 - l) * D ≤ Δ := by
    intro l hl0 hl1
    have hz := hw.2 _ (liftK_conv P hb1 K hK.2.1 hw.1 hw' hl0.le hl1)
    have cv := half_conv hb1 hb2 w.2 w'.2 hl0.le hl1
    have cu := half_conv hs1 hs2 w.1 w'.1 hl0.le hl1
    have cu' := mul_le_mul_of_nonneg_left cu hmu.le
    have hlin : dotV g ((1 - l) • w.1 + l • w'.1) = (1 - l) * dotV g w.1 + l * dotV g w'.1 := by
      rw [NSI.MOV.dotV_add_right, NSI.MOV.dotV_smul_right, NSI.MOV.dotV_smul_right]
    unfold Fobj at hz hDe
    simp only at hz
    rw [hlin] at hz
    have h3 : l * ((1 - l) * D) ≤ l * Δ := by
      rw [hDe, hD]; nlinarith
    exact le_of_mul_le_mul_left h3 hl0
  have hΔ0 : 0 ≤ Δ := by have := key 1 one_pos le_rfl; simpa using this
  by_contra hc
  rw [not_le] at hc
  have hDp : 0 < D := lt_of_le_of_lt hΔ0 hc
  have := key ((D - Δ) / (2 * D)) (div_pos (by linarith) (by linarith))
    (by rw [div_le_one (by linarith)]; linarith)
  have e : (1 - (D - Δ) / (2 * D)) * D = (D + Δ) / 2 := by field_simp; ring
  rw [e] at this
  linarith

theorem card_fac_e (hd : 0 < d) : (d : ℝ) ^ (1 / 1 - 1 / (1 + 1 / L d)) ≤ Real.exp 1 := by
  have hL := NSI.MOV.L_pos d
  have hdp : (0:ℝ) < d := by exact_mod_cast hd
  have e : (1 / 1 - 1 / (1 + 1 / L d)) = 1 / (L d + 1) := by field_simp; ring
  rw [e, Real.rpow_def_of_pos hdp]
  have h1 : Real.log d ≤ L d := NSI.MOV.log_le_L d hdp (by linarith)
  have h2 : Real.log d * (1 / (L d + 1)) ≤ 1 := by
    rw [mul_one_div, div_le_one (by linarith)]; linarith
  exact Real.exp_le_exp.2 h2

theorem lpTop_eq (g : Vec d) : lpNorm ⊤ g = supAbs g := by
  unfold NondualStable.Optimization.lpNorm RegimeDRCVaR.normM supAbs
  rw [PiLp.norm_eq_ciSup]
  simp [Real.norm_eq_abs]

theorem int_le_sqrt {f : Vec d → ℝ} (hf : Integrable f (gaussian d))
    (hf2 : Integrable (fun g => f g ^ 2) (gaussian d)) :
    ∫ g, f g ∂(gaussian d) ≤ Real.sqrt (∫ g, f g ^ 2 ∂(gaussian d)) := by
  set m := ∫ g, f g ∂(gaussian d)
  have h0 : 0 ≤ ∫ g, (f g - m) ^ 2 ∂(gaussian d) := integral_nonneg fun g => sq_nonneg _
  have e : ∫ g, (f g - m) ^ 2 ∂(gaussian d) = ∫ g, f g ^ 2 ∂(gaussian d) - m ^ 2 := by
    have : (fun g => (f g - m) ^ 2) = fun g => (f g ^ 2 - 2 * m * f g) + m ^ 2 := by
      ext g; ring
    rw [this, integral_add (f := fun g => f g ^ 2 - 2 * m * f g) (g := fun _ => m ^ 2)
      ((hf2.sub (hf.const_mul _))) (integrable_const _),
      integral_sub (f := fun g => f g ^ 2) (g := fun g => 2 * m * f g) hf2 (hf.const_mul _),
      integral_const_mul]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
    ring
  rw [e] at h0
  calc m ≤ |m| := le_abs_self m
    _ = Real.sqrt (m ^ 2) := (Real.sqrt_sq_eq_abs m).symm
    _ ≤ Real.sqrt (∫ g, f g ^ 2 ∂(gaussian d)) := Real.sqrt_le_sqrt (by linarith)

theorem per_t {H : ℕ} {P : SP} {K : ℕ → Set (Vec d)} (hS : NSI.MOV.Setting d H P K) {t : ℕ}
    (ht : t < H) (g : Vec d) :
    (P.b - 1) / 2 * nrm P.b ((wstar P (K (t + 1)) g).2 - (wstar P (K t) g).2) ^ 2 +
      Real.exp (-2) / 2 * P.mu / L d *
        nrm 1 ((wstar P (K (t + 1)) g).1 - (wstar P (K t) g).1) ^ 2 ≤ NSI.MOV.Dl P K t g := by
  have hP := hS.2.2.1
  have h := sharp_gap hP (hS.2.2.2.2.2.1 t ht.le) (hS.2.2.2.2.2.1 (t + 1) ht)
    (hS.2.2.2.2.2.2 t ht) g
  set x := (wstar P (K (t + 1)) g).1 - (wstar P (K t) g).1
  have hmu := hP.2.2.2.2.2.1
  have hL := NSI.MOV.L_pos d
  have hsL : P.s - 1 = 1 / L d := by rw [hS.2.2.2.2.1]; ring
  have hcard := nrm_le_card (d := d) (le_refl (1 : ℝ)) hP.2.2.2.1.le x
  have he := card_fac_e (d := d) hS.1
  rw [← hS.2.2.2.2.1] at he
  have hn := nrm_nonneg P.s x
  have hn1 := nrm_nonneg 1 x
  have hx : nrm 1 x ≤ Real.exp 1 * nrm P.s x :=
    hcard.trans (mul_le_mul_of_nonneg_right he hn)
  have hx2 : Real.exp (-2) * nrm 1 x ^ 2 ≤ nrm P.s x ^ 2 := by
    have h2 : nrm 1 x ^ 2 ≤ (Real.exp 1 * nrm P.s x) ^ 2 := pow_le_pow_left₀ hn1 hx 2
    have e : Real.exp (-2) * (Real.exp 1 * nrm P.s x) ^ 2 = nrm P.s x ^ 2 := by
      rw [mul_pow, ← mul_assoc, ← Real.exp_nat_mul, ← Real.exp_add]; norm_num
    calc Real.exp (-2) * nrm 1 x ^ 2 ≤ Real.exp (-2) * (Real.exp 1 * nrm P.s x) ^ 2 :=
          mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
      _ = _ := e
  have h3 : Real.exp (-2) / 2 * P.mu / L d * nrm 1 x ^ 2 ≤ P.mu * (P.s - 1) / 2 * nrm P.s x ^ 2 := by
    rw [hsL]
    have e1 : Real.exp (-2) / 2 * P.mu / L d * nrm 1 x ^ 2 =
        P.mu / (2 * L d) * (Real.exp (-2) * nrm 1 x ^ 2) := by field_simp
    have e2 : P.mu * (1 / L d) / 2 * nrm P.s x ^ 2 = P.mu / (2 * L d) * nrm P.s x ^ 2 := by
      field_simp
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_left hx2 (by positivity)
  unfold NSI.MOV.Dl
  linarith

end sharp
end UCBridge

open UCBridge NSI in
open scoped Pointwise in
theorem solution :
    ∃ C : ℝ, 0 < C ∧ ∀ (p q : ℝ≥0∞), admissible p q →
      ∀ (d H : ℕ), 0 < d → 1 ≤ H → ∀ R : ℝ, 0 < R →
      ∀ K : ℕ → Set (Vec d), Nested p R H K →
      (∀ t ≤ H, CenterWellDefined p q R H (K t)) ∧
      (∀ g : Vec d,
        (∀ t < H, 0 ≤ increment p q R H K t g) ∧
        ((tailExponent q).toReal - 1) / 2 *
          (∑ t ∈ Finset.range H, (lpNorm (tailExponent q)
            ((optimizer p q R H (K (t + 1)) g).2 - (optimizer p q R H (K t) g).2)) ^ 2) +
        (Real.exp (-2) / 2) * mu p q R H / L d *
          (∑ t ∈ Finset.range H, (lpNorm 1
            ((optimizer p q R H (K (t + 1)) g).1 - (optimizer p q R H (K t) g).1)) ^ 2)
          ≤ totalIncrement p q R H K g ∧
        totalIncrement p q R H K g ≤ (radius p (tailExponent q) R H) ^ 2 +
          2 * eta p q d R H * radius p 1 R H * lpNorm ⊤ g) ∧
      Integrable (totalIncrement p q R H K) (gaussian d) ∧
      Integrable (fun g => (totalIncrement p q R H K g) ^ 2) (gaussian d) ∧
      (∫ g, totalIncrement p q R H K g ∂gaussian d) ≤
        Real.sqrt (∫ g, (totalIncrement p q R H K g) ^ 2 ∂gaussian d) ∧
      Real.sqrt (∫ g, (totalIncrement p q R H K g) ^ 2 ∂gaussian d) ≤
        C * (radius p (tailExponent q) R H) ^ 2 := by
  refine ⟨6, by norm_num, ?_⟩
  intro p q hadm d H hd hH R hR K hK
  obtain ⟨h1p, hpq, hp2, hq⟩ := hadm
  set b := (tailExponent q).toReal with hbdef
  have hb1 : 1 < b := tail_gt_one hq
  have hb2 : b ≤ 2 := tail_le_two q
  have hptop : p ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofNat_ne_top hp2
  set a := p.toReal with hadef
  have ha1 : 1 ≤ a := by
    have := ENNReal.toReal_mono hptop h1p; simpa using this
  have hptail : p ≤ tailExponent q := le_min hpq hp2
  have hab : a ≤ b := ENNReal.toReal_mono (tail_ne_top q) hptail
  have B : BD p q a b d H R :=
    { hp := ENNReal.ofReal_toReal hptop
      hqb := ENNReal.ofReal_toReal (tail_ne_top q)
      ha := ha1, hab := hab, hb2 := hb2, hb1 := hb1
      hra := recip_eq hptop
      hrb := recip_eq (tail_ne_top q)
      hR := hR, hH := hH }
  have hL := mkP_lift (d := d) ha1 hab hb2 hb1 H
  set P := mkP a b d H with hPdef
  set K' : ℕ → Set (Vec d) := fun t => R⁻¹ • K t with hK'
  have hK'b : ∀ t ≤ H, (K' t).Nonempty ∧ IsCompact (K' t) ∧ Convex ℝ (K' t) ∧
      K' t ⊆ NSI.Ba P.a := by
    intro t ht
    obtain ⟨hne, hc, hcv, hball⟩ := hK.1 t ht
    refine ⟨hne.smul_set, hc.smul _, hcv.smul _, fun x hx => ?_⟩
    have hx' := hball ((mem_scale hR (K t) x).1 hx)
    simp only [ball, Set.mem_ofPred_eq] at hx'
    rw [lp_p B, nrm_smul (by linarith), abs_of_pos hR] at hx'
    show nrm a x ≤ 1
    nlinarith
  have hK'n : ∀ t < H, K' (t + 1) ⊆ K' t := fun t ht => Set.smul_set_mono (hK.2 t ht)
  have hS := NSI.MOV.setting_of hd hH hL hK'b hK'n
  have hPG := hS.2.2.1
  have hKG : ∀ t ≤ H, NSI.MOV.KG P (K' t) := hS.2.2.2.2.2.1
  have hηR : P.eta * P.R1 * Real.sqrt (L d) = P.Rb ^ 2 := hS.2.2.2.1
  have heta : 0 < P.eta := hPG.2.2.2.2.2.2.1
  have hR1 : 0 < P.R1 := hPG.2.2.2.2.2.2.2.1
  have hval : ∀ t ≤ H, ∀ g, value p q R H (K t) g = R ^ 2 * NSI.MOV.mval P (K' t) g := by
    intro t ht g
    unfold value
    rw [optimizer_eq B hPG (hKG t ht), pot_eq B]
    rfl
  have hinc : ∀ t < H, ∀ g, increment p q R H K t g = R ^ 2 * NSI.MOV.Dl P K' t g := by
    intro t ht g
    unfold increment NSI.MOV.Dl
    rw [hval (t + 1) ht, hval t ht.le]
    ring
  have hTI : totalIncrement p q R H K =
      fun g => R ^ 2 * ∑ t ∈ Finset.range H, NSI.MOV.Dl P K' t g := by
    ext g
    unfold totalIncrement
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun t ht => hinc t (Finset.mem_range.1 ht) g
  have hDi : ∀ t ∈ Finset.range H, Integrable (NSI.MOV.Dl P K' t) (gaussian d) := by
    intro t ht
    have ht' := Finset.mem_range.1 ht
    exact NSI.MOV.gap_int hd hPG (hKG t ht'.le) (hKG (t + 1) ht') (hK'n t ht')
  have hcont : Continuous (fun g => R ^ 2 * ∑ t ∈ Finset.range H, NSI.MOV.Dl P K' t g) := by
    refine continuous_const.mul (continuous_finsetSum _ fun t ht => ?_)
    have ht' := Finset.mem_range.1 ht
    exact (NSI.MOV.mval_cont hPG (hKG (t + 1) ht')).sub (NSI.MOV.mval_cont hPG (hKG t ht'.le))
  obtain ⟨hYi, hYv⟩ := NSI.MOV.Yd_int hd
  set E := P.eta * P.R1 with hE
  have hE0 : 0 ≤ E := mul_nonneg heta.le hR1.le
  have hsq : ∀ g, (R ^ 2 * ∑ t ∈ Finset.range H, NSI.MOV.Dl P K' t g) ^ 2 ≤
      R ^ 4 * (2 * P.Rb ^ 4 + 8 * E ^ 2 * NSI.MOV.Yd d g) := by
    intro g
    have h0 : 0 ≤ ∑ t ∈ Finset.range H, NSI.MOV.Dl P K' t g :=
      Finset.sum_nonneg fun t ht => NSI.MOV.Dl_nonneg hS (Finset.mem_range.1 ht) g
    have h1 := NSI.MOV.Sm_le hS g
    have hσ := NSI.MOV.supAbs_sq_le hd g
    have hσ0 := supAbs_nonneg g
    set S := ∑ t ∈ Finset.range H, NSI.MOV.Dl P K' t g
    have h2 : S ^ 2 ≤ (P.Rb ^ 2 + 2 * E * supAbs g) ^ 2 := pow_le_pow_left₀ h0 (by rw [hE]; linarith) 2
    have h3 : (P.Rb ^ 2 + 2 * E * supAbs g) ^ 2 ≤ 2 * P.Rb ^ 4 + 8 * E ^ 2 * supAbs g ^ 2 := by
      nlinarith [sq_nonneg (P.Rb ^ 2 - 2 * E * supAbs g)]
    have h4 : 8 * E ^ 2 * supAbs g ^ 2 ≤ 8 * E ^ 2 * NSI.MOV.Yd d g :=
      mul_le_mul_of_nonneg_left hσ (by positivity)
    have h5 : (R ^ 2 * S) ^ 2 = R ^ 4 * S ^ 2 := by ring
    rw [h5]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hBi : Integrable (fun g => R ^ 4 * (2 * P.Rb ^ 4 + 8 * E ^ 2 * NSI.MOV.Yd d g))
      (gaussian d) := ((integrable_const _).add (hYi.const_mul _)).const_mul _
  have hI1 : Integrable (totalIncrement p q R H K) (gaussian d) := by
    rw [hTI]; exact (integrable_finsetSum _ hDi).const_mul _
  have hI2 : Integrable (fun g => (totalIncrement p q R H K g) ^ 2) (gaussian d) := by
    rw [hTI]
    exact NSI.MOV.int_dom (hcont.pow 2) hBi (fun g => by
      rw [abs_of_nonneg (sq_nonneg _)]; exact hsq g)
  refine ⟨fun t ht => cwd B hPG (hKG t ht), fun g => ⟨?_, ?_, ?_⟩, hI1, hI2,
    int_le_sqrt hI1 hI2, ?_⟩
  · intro t ht
    rw [hinc t ht g]
    exact mul_nonneg (sq_nonneg _) (NSI.MOV.Dl_nonneg hS ht g)
  · rw [mu_eq B, hTI]
    have hopt : ∀ t ≤ H, optimizer p q R H (K t) g = R • wstar P (K' t) g :=
      fun t ht => optimizer_eq B hPG (hKG t ht) g
    have e : ∀ t ∈ Finset.range H,
        (lpNorm (tailExponent q) ((optimizer p q R H (K (t + 1)) g).2 -
          (optimizer p q R H (K t) g).2)) ^ 2 =
        R ^ 2 * nrm P.b ((wstar P (K' (t + 1)) g).2 - (wstar P (K' t) g).2) ^ 2 := by
      intro t ht
      have ht' := Finset.mem_range.1 ht
      rw [hopt (t + 1) ht', hopt t ht'.le, Prod.smul_snd, Prod.smul_snd, ← smul_sub, lp_b B,
        nrm_smul (by show (0:ℝ) < b; linarith), abs_of_pos hR]
      ring
    have e' : ∀ t ∈ Finset.range H,
        (lpNorm 1 ((optimizer p q R H (K (t + 1)) g).1 - (optimizer p q R H (K t) g).1)) ^ 2 =
        R ^ 2 * nrm 1 ((wstar P (K' (t + 1)) g).1 - (wstar P (K' t) g).1) ^ 2 := by
      intro t ht
      have ht' := Finset.mem_range.1 ht
      rw [hopt (t + 1) ht', hopt t ht'.le, Prod.smul_fst, Prod.smul_fst, ← smul_sub, lp_1,
        nrm_smul (by norm_num), abs_of_pos hR]
      ring
    rw [Finset.sum_congr rfl e, Finset.sum_congr rfl e', ← Finset.mul_sum, ← Finset.mul_sum]
    have hsum := Finset.sum_le_sum fun t (ht : t ∈ Finset.range H) =>
      per_t hS (Finset.mem_range.1 ht) g
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
    have key : ∀ A B S : ℝ, (P.b - 1) / 2 * A + Real.exp (-2) / 2 * P.mu / L d * B ≤ S →
        (P.b - 1) / 2 * (R ^ 2 * A) + Real.exp (-2) / 2 * P.mu / L d * (R ^ 2 * B) ≤
          R ^ 2 * S := by
      intro A B S h
      nlinarith [mul_le_mul_of_nonneg_left h (sq_nonneg R)]
    exact key _ _ _ hsum
  · rw [hTI, radiusb B, radius1 B, eta_eq B, lpTop_eq]
    have h1 := NSI.MOV.Sm_le hS g
    have := mul_le_mul_of_nonneg_left h1 (sq_nonneg R)
    simp only
    nlinarith [this]
  · have hint : ∫ g, (totalIncrement p q R H K g) ^ 2 ∂gaussian d ≤ (6 * (R * P.Rb) ^ 2) ^ 2 := by
      rw [hTI]
      have hm := integral_mono (NSI.MOV.int_dom (hcont.pow 2) hBi (fun g => by
        rw [abs_of_nonneg (sq_nonneg _)]; exact hsq g)) hBi hsq
      refine hm.trans ?_
      rw [integral_const_mul, integral_add (f := fun _ => 2 * P.Rb ^ 4)
        (g := fun g => 8 * E ^ 2 * NSI.MOV.Yd d g) (integrable_const _) (hYi.const_mul _),
        integral_const_mul (8 * E ^ 2) (fun g => NSI.MOV.Yd d g), hYv]
      simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
      have hlog : Real.log (d * Real.sqrt 2) ≤ L d := by
        have hd' : (0:ℝ) < d := by exact_mod_cast hd
        have h2 : Real.sqrt 2 ≤ 2 := by
          rw [Real.sqrt_le_left (by norm_num)]; norm_num
        exact NSI.MOV.log_le_L d (by positivity) (by nlinarith)
      have hL1 := NSI.MOV.L_pos d
      have hE2 : E ^ 2 * L d = P.Rb ^ 4 := by
        have := congrArg (· ^ 2) hηR
        rw [mul_pow, Real.sq_sqrt (by linarith)] at this
        rw [hE]; nlinarith
      have h8 : 8 * E ^ 2 * (4 * Real.log (d * Real.sqrt 2)) ≤ 32 * P.Rb ^ 4 := by
        have := mul_le_mul_of_nonneg_left hlog (sq_nonneg E)
        nlinarith
      have hR4 : 0 ≤ R ^ 4 := by positivity
      have := mul_le_mul_of_nonneg_left (add_le_add_right h8 (2 * P.Rb ^ 4)) hR4
      nlinarith [sq_nonneg (P.Rb ^ 2), sq_nonneg R]
    rw [radiusb B]
    calc Real.sqrt (∫ g, (totalIncrement p q R H K g) ^ 2 ∂gaussian d)
        ≤ Real.sqrt ((6 * (R * P.Rb) ^ 2) ^ 2) := Real.sqrt_le_sqrt hint
      _ = 6 * (R * P.Rb) ^ 2 := Real.sqrt_sq (by positivity)
