-- Prove2me | solution 1 for NondualStable.Optimization.gaussian_movement
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T14:18:36.603055+00:00
-- url     : https://prove2.me/submissions/3c667878-b801-4ea4-96b3-61df2a795ea3

import Definitions.hex_47.hex_85.Def_NSP_U6

open MeasureTheory ProbabilityTheory
open scoped ENNReal
open NondualStable.Optimization

namespace GMBridge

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

theorem rate_eq {p q : ℝ≥0∞} (hp : p ≠ ⊤) (hq : 1 < q) :
    1 - rate p q = 1 / (tailExponent q).toReal - 1 / p.toReal + 1 / 2 := by
  unfold rate
  rw [recip_eq hp]
  rcases le_or_gt q 2 with h | h
  · have ht : tailExponent q = q := min_eq_left h
    have hqt : q ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofNat_ne_top h
    rw [recip_eq hqt, ht]
    have hb2 : q.toReal ≤ 2 := by
      have := tail_le_two q; rwa [ht] at this
    have hb1 : 1 < q.toReal := by
      have := tail_gt_one hq; rwa [ht] at this
    have : 1 / 2 ≤ 1 / q.toReal := one_div_le_one_div_of_le (by linarith) hb2
    rw [max_eq_left (by linarith)]
    ring
  · have ht : tailExponent q = 2 := min_eq_right h.le
    rw [ht]
    have hr : recip q ≤ 1 / 2 := by
      unfold recip
      have h1 : q⁻¹ ≤ 2⁻¹ := ENNReal.inv_le_inv.2 h.le
      have := ENNReal.toReal_mono (by simp) h1
      simpa using this
    rw [max_eq_right (by linarith)]
    simp
    ring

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

end GMBridge

open GMBridge NSI in
open scoped Pointwise in
theorem solution (q : ℝ≥0∞) (hq : 1 < q) :
    ∃ C : ℝ, 0 < C ∧ ∀ p : ℝ≥0∞, admissible p q →
      ∀ d H : ℕ, 0 < d → 1 ≤ H → ∀ R : ℝ, 0 < R →
      ∀ K : ℕ → Set (Vec d), Nested p R H K →
        (∀ t ≤ H, CenterWellDefined p q R H (K t)) ∧
        movement q H (fun t => center p q R H (K t)) ≤ movementProfile C p q d R H := by
  set b := (tailExponent q).toReal with hbdef
  have hb1 : 1 < b := tail_gt_one hq
  have hb2 : b ≤ 2 := tail_le_two q
  obtain ⟨Cm, hCm, hMov⟩ := NSI.movement_thm (b - 1) (by linarith)
  refine ⟨Cm, hCm, ?_⟩
  intro p hadm d H hd hH R hR K hK
  obtain ⟨h1p, hpq, hp2, -⟩ := hadm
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
  refine ⟨fun t ht => cwd B hPG (hKG t ht), ?_⟩
  have hmov := hMov d H hd hH P hL (by simp [hPdef, mkP]) K' hK'b hK'n
  unfold movement movementProfile
  rw [rate_eq hptop hq, recip_eq (tail_ne_top q), ← hbdef, ← hadef]
  calc ∑ t ∈ Finset.range H, lpNorm q (center p q R H (K (t + 1)) - center p q R H (K t))
      ≤ ∑ t ∈ Finset.range H, R * nrm b (cK P (K' (t + 1)) - cK P (K' t)) := by
        refine Finset.sum_le_sum fun t ht => ?_
        have ht' := Finset.mem_range.1 ht
        rw [center_eq B hPG (hKG (t + 1) ht'), center_eq B hPG (hKG t ht'.le), ← smul_sub]
        refine (NSI.lpNorm_le_nrm q (a := b) hb1.le ?_ _).trans ?_
        · rw [B.hqb]; exact min_le_left _ _
        · rw [nrm_smul (by linarith), abs_of_pos hR]
    _ = R * ∑ t ∈ Finset.range H, nrm P.b (cK P (K' (t + 1)) - cK P (K' t)) := by
        rw [Finset.mul_sum]; rfl
    _ ≤ R * (Cm * (H : ℝ) ^ (1 / P.b - 1 / P.a + 1 / 2) *
          (1 + Real.sqrt (L d) * Real.log (2 * (H : ℝ)) ^ (1 - 1 / P.b))) :=
        mul_le_mul_of_nonneg_left hmov hR.le
    _ = _ := by simp only [hPdef, mkP]; ring
