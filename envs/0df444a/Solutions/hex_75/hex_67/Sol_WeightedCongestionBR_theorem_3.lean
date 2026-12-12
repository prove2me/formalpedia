-- Prove2me | solution 1 for WeightedCongestionBR.theorem_3
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-12T14:20:56.4423+00:00
-- url     : https://prove2.me/submissions/df272432-e3df-4b2d-ab2e-cef7d99bd676

import Mathlib
import Definitions.hex_7d.hex_53.Def_WeightedCongestionBR_runTime
import Definitions.hex_28.hex_3d.Def_WeightedCongestionBR_IsRatInstance
import Definitions.hex_16.hex_12.Def_WeightedCongestionBR_IsRun
import Definitions.hex_4b.hex_ad.Def_WeightedCongestionBR_sigmaSize
import Definitions.hex_a6.hex_9c.Def_WeightedCongestionBR_numMoves
import Definitions.hex_36.hex_2c.Def_WeightedCongestionBR_moveBound
import Definitions.hex_0f.hex_b4.Def_WeightedCongestionBR_rhoBar
import Definitions.hex_73.hex_be.Def_WeightedCongestionBR_IsGroupEq
import Theorems.hex_97.hex_6e.Thm_WeightedCongestionBR_lemma_2
import Theorems.hex_40.hex_4c.Thm_WeightedCongestionBR_lemma_5
import Theorems.hex_26.hex_4a.Thm_WeightedCongestionBR_lemma_6
import Theorems.hex_50.hex_c6.Thm_WeightedCongestionBR_lemma_7
import Theorems.hex_43.hex_64.Thm_WeightedCongestionBR_lemma_8
import Theorems.hex_41.hex_e6.Thm_WeightedCongestionBR_lemma_10
set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
open scoped NNReal
open HarksKlimm.Consistency WeightedCongestionBR
noncomputable section
namespace WC
/- Adaptation of shivm’s weighted smoothness proof, Prove2Me 5ded38ef-deb7-46d4-813e-2c265ecdec0d (Apache-2.0), with an additive slack. -/
noncomputable def gl {n r : ℕ} (G : Game n r) (s : G.Profile) (R : Finset (Fin n)) (e : Fin r) : ℝ :=
  ∑ u ∈ R, if e ∈ (s u).val then (G.demand u : ℝ) else 0

theorem load_eq {n r : ℕ} (G : Game n r) (s : G.Profile) (e : Fin r) :
    ((load G s e : ℝ≥0) : ℝ) = gl G s Finset.univ e := by
  unfold load gl
  rw [NNReal.coe_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  split_ifs <;> simp

theorem gl_split {n r : ℕ} (G : Game n r) (s : G.Profile) (R : Finset (Fin n)) (e : Fin r) :
    gl G s Finset.univ e = gl G s Rᶜ e + gl G s R e := by
  unfold gl
  rw [← Finset.sum_add_sum_compl R]
  ring

theorem gl_nonneg {n r : ℕ} (G : Game n r) (s : G.Profile) (R : Finset (Fin n)) (e : Fin r) :
    0 ≤ gl G s R e := by
  unfold gl
  refine Finset.sum_nonneg (fun u _ => ?_)
  split_ifs
  · exact NNReal.coe_nonneg _
  · exact le_rfl

theorem eval_mono (P : Polynomial ℝ) (hP : ∀ j, 0 ≤ P.coeff j) (a b : ℝ) (ha : 0 ≤ a)
    (hab : a ≤ b) : P.eval a ≤ P.eval b := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range]
  refine Finset.sum_le_sum (fun i _ => ?_)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha hab i) (hP i)

theorem swap {n r : ℕ} (G : Game n r) (t : G.Profile) (R : Finset (Fin n)) (F : Fin r → ℝ) :
    ∑ u ∈ R, ∑ e ∈ (t u).val, (G.demand u : ℝ) * F e = ∑ e : Fin r, gl G t R e * F e := by
  unfold gl
  simp_rw [Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun u _ => ?_)
  simp_rw [ite_mul, zero_mul]
  rw [Finset.sum_ite_mem_eq]

theorem gl_update_le {n r : ℕ} (G : Game n r) (s : G.Profile) (u : Fin n) (t : G.Strategy u)
    (e : Fin r) (he : e ∈ t.val) :
    gl G (Function.update s u t) Finset.univ e ≤ gl G s Finset.univ e + G.demand u := by
  unfold gl
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u), ← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
  have hS : ∑ v ∈ Finset.univ.erase u,
      (if e ∈ (Function.update s u t v).val then (G.demand v : ℝ) else 0) =
      ∑ v ∈ Finset.univ.erase u, (if e ∈ (s v).val then (G.demand v : ℝ) else 0) := by
    refine Finset.sum_congr rfl (fun v hv => ?_)
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hv)]
  rw [hS, Function.update_self, if_pos he]
  have h0 : 0 ≤ (if e ∈ (s u).val then (G.demand u : ℝ) else 0) := by
    split_ifs
    · exact NNReal.coe_nonneg _
    · exact le_rfl
  linarith

theorem demand_le_gl {n r : ℕ} (G : Game n r) (t : G.Profile) (R : Finset (Fin n)) (u : Fin n)
    (hu : u ∈ R) (e : Fin r) (he : e ∈ (t u).val) : (G.demand u : ℝ) ≤ gl G t R e := by
  unfold gl
  have hle := Finset.single_le_sum (f := fun v => if e ∈ (t v).val then (G.demand v : ℝ) else 0)
    (fun v _ => by
      show 0 ≤ (if e ∈ (t v).val then (G.demand v : ℝ) else 0)
      split_ifs
      · exact NNReal.coe_nonneg _
      · exact le_rfl) hu
  simp only [he, ↓reduceIte] at hle
  exact hle

theorem groupCost_eq {n r : ℕ} (G : Game n r) (P : Fin r → Polynomial ℝ)
    (hcost : ∀ e (x : ℝ≥0), G.cost e x = (P e).eval (x : ℝ)) (R : Finset (Fin n)) (t : G.Profile) :
    groupCost G R t = ∑ e : Fin r, gl G t R e * (P e).eval (gl G t Rᶜ e + gl G t R e) := by
  unfold groupCost privateCost
  refine (swap G t R (fun e => G.cost e (load G t e))).trans ?_
  refine Finset.sum_congr rfl (fun e _ => ?_)
  show gl G t R e * G.cost e (load G t e) = _
  rw [hcost e, load_eq, gl_split G t R e]

theorem relaxed {n r : ℕ} (G : Game n r) (d : ℕ) (ρ : ℝ) (hd : 1 ≤ d) (hρ : 1 ≤ ρ)
    (hG : CongestionApproxPNE.IsPolyGame d G) (R : Finset (Fin n)) (s sStar : G.Profile)
    (b : ℝ) (hb : 0 ≤ b)
    (hs : ∀ u ∈ R, ∀ t : G.Strategy u,
      privateCost G s u ≤ ρ * privateCost G (Function.update s u t) u + b) (hout : ∀ u ∉ R, s u = sStar u) :
    groupCost G R s ≤ genGolden d ρ ^ (d + 1) * (groupCost G R sStar + n*b) := by
  choose P hdeg hcoef hcost using hG
  obtain ⟨l, m, hm0, hml, hsm, hΦ⟩ := (lemma_2 d ρ hd hρ).2
  have hmρ : m * ρ < 1 := (lt_div_iff₀ (show 0 < ρ by linarith)).mp hml
  have hl : 1 ≤ l := by
    have h := hsm 0 1 0 (by norm_num) (by norm_num) (by norm_num) 1
      ⟨by simp, fun i => by simp [Polynomial.coeff_one]; split <;> norm_num⟩
    simpa using h
  have hρ0 : 0 < ρ := by linarith
  have hz : ∀ e, gl G sStar Rᶜ e = gl G s Rᶜ e := by
    intro e
    unfold gl
    refine Finset.sum_congr rfl (fun v hv => ?_)
    rw [hout v (Finset.mem_compl.mp hv)]
  have hCs := groupCost_eq G P hcost R s
  have hCst := groupCost_eq G P hcost R sStar
  simp only [hz] at hCst
  -- equilibrium step
  have heq : groupCost G R s ≤ ρ * (∑ e : Fin r, gl G sStar R e *
      (P e).eval (gl G s Rᶜ e + gl G s R e + gl G sStar R e)) + (n:ℝ)*b := by
    have h1 : ∀ u ∈ R, privateCost G s u ≤ ρ * (∑ e ∈ (sStar u).val, (G.demand u : ℝ) *
        (P e).eval (gl G s Rᶜ e + gl G s R e + gl G sStar R e)) + b := by
      intro u hu
      refine le_trans (hs u hu (sStar u)) ?_
      apply add_le_add_left
      refine mul_le_mul_of_nonneg_left ?_ hρ0.le
      unfold privateCost
      rw [Function.update_self]
      refine Finset.sum_le_sum (fun e he => ?_)
      rw [hcost e, load_eq]
      refine mul_le_mul_of_nonneg_left ?_ (NNReal.coe_nonneg _)
      refine eval_mono (P e) (hcoef e) _ _ (gl_nonneg G _ _ e) ?_
      have a1 := gl_update_le G s u (sStar u) e he
      have a2 := demand_le_gl G sStar R u hu e he
      rw [gl_split G s R e] at a1
      linarith
    unfold groupCost
    calc ∑ u ∈ R, privateCost G s u
        ≤ ∑ u ∈ R, (ρ * (∑ e ∈ (sStar u).val, (G.demand u : ℝ) *
            (P e).eval (gl G s Rᶜ e + gl G s R e + gl G sStar R e)) + b) := Finset.sum_le_sum h1
      _ ≤ ρ * (∑ e : Fin r, gl G sStar R e *
            (P e).eval (gl G s Rᶜ e + gl G s R e + gl G sStar R e)) + n*b := by
          rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,← Finset.mul_sum]
          refine add_le_add ?_ (mul_le_mul_of_nonneg_right (by exact_mod_cast (Finset.card_le_univ R).trans_eq (Fintype.card_fin n)) hb)
          apply le_of_eq
          congr 1
          exact swap G sStar R _
  -- smoothness step
  have hsmooth : ∑ e : Fin r, gl G sStar R e *
      (P e).eval (gl G s Rᶜ e + gl G s R e + gl G sStar R e) ≤
      l * groupCost G R sStar + m * groupCost G R s := by
    rw [hCs, hCst, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum (fun e _ => ?_)
    have := hsm (gl G s R e) (gl G sStar R e) (gl G s Rᶜ e) (gl_nonneg G _ _ e) (gl_nonneg G _ _ e)
      (gl_nonneg G _ _ e) (P e) ⟨hdeg e, hcoef e⟩
    linarith
  have hfin : groupCost G R s ≤ ρ * (l * groupCost G R sStar + m * groupCost G R s) + n*b :=
    le_trans heq (add_le_add_left (mul_le_mul_of_nonneg_left hsmooth hρ0.le) _)
  rw [hΦ, div_mul_eq_mul_div, le_div_iff₀ (show (0:ℝ) < 1 - m * ρ by linarith)]
  have hk : 1 ≤ l * ρ := one_le_mul_of_one_le_of_one_le hl hρ
  have hadd := mul_le_mul_of_nonneg_right hk (show 0 ≤ (n:ℝ)*b by positivity)
  linarith

variable {n r d m : ℕ} {G : Game n r} {sinit : G.Profile}
abbrev θ (d : ℕ) := alphaC d + 1/pConst d
lemma apos (d : ℕ) : 0 < alphaC d := by unfold alphaC; positivity
lemma pbound (hd : 1 ≤ d) : alphaC d + 3 ≤ pConst d := by
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have h1 : 1 ≤ (4*(d:ℝ))^(d+1) := one_le_pow₀ (by linarith)
  unfold pConst alphaC
  nlinarith [mul_le_mul_of_nonneg_left h1
    (show 0 ≤ (2*(d:ℝ)+3)*(d+1) by positivity)]
lemma pbig (hd : 1 ≤ d) : 4 ≤ pConst d := by
  have h := pbound hd
  unfold alphaC at h; linarith [Nat.cast_nonneg (α := ℝ) d]
lemma ppos (hd : 1 ≤ d) : 0 < pConst d := by linarith [pbig hd]
lemma theta_lb (hd : 1 ≤ d) : 1 ≤ θ d := by
  unfold θ alphaC
  linarith [Nat.cast_nonneg (α := ℝ) d, one_div_pos.mpr (ppos hd)]
lemma theta_ub (hd : 1 ≤ d) : θ d ≤ pConst d := by
  unfold θ
  linarith [pbound hd, (div_le_self (show (0:ℝ) ≤ 1 by norm_num)
    (show 1 ≤ pConst d by linarith [pbig hd]))]
lemma gbig (n d m : ℕ) : 1 ≤ gConst n d m := by
  unfold gConst pConst; exact le_add_of_nonneg_left (by positivity)

lemma costmono (hG : CongestionApproxPNE.IsPolyGame d G) (e : Fin r) :
    Monotone (G.cost e) := by
  obtain ⟨P,_,h,hc⟩ := hG e
  intro x y hxy
  rw [hc,hc]
  exact eval_mono P h _ _ (NNReal.coe_nonneg _) hxy

lemma private_low (hG : CongestionApproxPNE.IsPolyGame d G) (s : G.Profile) (u : Fin n) :
    cmin G ≤ privateCost G s u := by
  unfold cmin privateCost
  refine le_trans (Finset.inf'_le _ (Finset.mem_univ u)) ?_
  refine le_trans (Finset.inf'_le _ (s u).property) ?_
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro e he
  refine mul_le_mul_of_nonneg_left (costmono hG e ?_) (NNReal.coe_nonneg _)
  change (G.demand u : ℝ) ≤ (load G s e : ℝ)
  rw [load_eq]
  exact demand_le_gl G s _ u (Finset.mem_univ u) e he

lemma cmax_upper (s : G.Profile) (u : Fin n) : privateCost G s u ≤ cmax G s :=
  Finset.le_sup' _ (Finset.mem_univ u)
lemma cmax_pos (hG : CongestionApproxPNE.IsPolyGame d G) (hcmin : 0 < cmin G)
    (s : G.Profile) : 0 < cmax G s :=
  hcmin.trans_le ((private_low hG s ⟨0,G.players_pos⟩).trans (cmax_upper s _))

lemma bpos (hG : CongestionApproxPNE.IsPolyGame d G) (hcmin : 0 < cmin G)
    (s : G.Profile) (m i : ℕ) : 0 < bnd G d m s i :=
  div_pos (cmax_pos hG hcmin _) (pow_pos (lt_of_lt_of_le zero_lt_one (gbig _ _ _)) _)

lemma bmono (hG : CongestionApproxPNE.IsPolyGame d G) (hcmin : 0 < cmin G)
    (s : G.Profile) (m : ℕ) : Antitone (bnd G d m s) := by
  intro i j h
  exact div_le_div_of_nonneg_left (cmax_pos hG hcmin _).le
    (pow_pos (lt_of_lt_of_le zero_lt_one (gbig _ _ _)) _) (pow_le_pow_right₀ (gbig _ _ _) h)

lemma bstep (s : G.Profile) (d m i : ℕ) :
    bnd G d m s (i+1) * gConst n d m = bnd G d m s i := by
  unfold bnd; rw [pow_succ,← div_div,div_mul_cancel₀ _ (by linarith [gbig n d m])]

lemma strong_improve {ρ : ℝ} (hρ : 0 ≤ ρ) {s : G.Profile} {u : Fin n} {t : G.Strategy u}
    (h : HasRhoMove G ρ s u) (ht : IsBestResponse G s u t) :
    ρ * privateCost G (Function.update s u t) u < privateCost G s u := by
  obtain ⟨t',h'⟩ := h
  exact (mul_le_mul_of_nonneg_left (ht t') hρ).trans_lt h'

lemma move_data (hd : 1 ≤ d) (hG : CongestionApproxPNE.IsPolyGame d G) (hcmin : 0 < cmin G)
    {c c' : Config G} (h : AlgStep G d m sinit c c') (he : c'.phase = c.phase) :
    c'.F = c.F ∧ ∃ u : Fin n, ∃ t : G.Strategy u,
    (c.phase ≠ 0 → u ∉ c.F) ∧ c'.s = Function.update c.s u t ∧ c.s u ≠ c'.s u ∧
    bnd G d m sinit (c.phase+1) ≤ privateCost G c.s u ∧
    θ d * privateCost G c'.s u < privateCost G c.s u ∧
    (c.phase ≠ 0 → privateCost G c'.s u ≤ bnd G d m sinit c.phase ∨
      pConst d * privateCost G c'.s u < privateCost G c.s u) := by
  have hp := ppos hd
  have hθ := theta_lb hd
  have hneq (s : G.Profile) (u : Fin n) (t : G.Strategy u)
      (h : θ d * privateCost G (Function.update s u t) u < privateCost G s u) :
      s u ≠ (Function.update s u t) u := by
    rw [Function.update_self]
    rintro rfl
    rw [Function.update_eq_self] at h
    exact (not_lt.mpr (le_mul_of_one_le_left (hcmin.le.trans (private_low hG s u)) hθ)) h
  cases h with
  | move0 u t hz hb h ht =>
    have hs := strong_improve (by linarith : 0 ≤ θ d) h ht
    refine ⟨rfl,u,t,fun h => False.elim (h hz),rfl,hneq _ _ _ hs,by simpa [hz] using hb,hs,fun h => False.elim (h hz)⟩
  | end0 hz _ => simp [hz] at he
  | endI _ _ _ => simp at he
  | moveI u t _ _ hu h ht =>
    refine ⟨rfl,u,t,fun _ => hu,rfl,?_⟩
    rcases h with ⟨hb,hb',h⟩ | ⟨hb,h⟩
    · have hs := strong_improve (by linarith : 0 ≤ θ d) h ht
      have hn := hcmin.le.trans (private_low hG (Function.update c.s u t) u)
      exact ⟨hneq _ _ _ hs,hb,hs,fun _ => Or.inl
        ((le_mul_of_one_le_left hn hθ).trans (hs.trans hb').le)⟩
    · have hs := strong_improve hp.le h ht
      have hn := hcmin.le.trans (private_low hG (Function.update c.s u t) u)
      have hl := (mul_le_mul_of_nonneg_right (theta_ub hd) hn).trans_lt hs
      exact ⟨hneq _ _ _ hl,(bmono hG hcmin sinit m (Nat.le_succ _)).trans hb,hl, fun _ => Or.inr hs⟩
lemma zip_extend {α : Type} {l : List α} {a : α} (b : α) (h : l.getLast? = some a) :
    (l ++ [b]).zip (l ++ [b]).tail = l.zip l.tail ++ [(a,b)] := by
  obtain ⟨l,rfl⟩ := List.getLast?_eq_some_iff.mp h
  induction l with
  | nil => rfl
  | cons u l ih =>
    cases l with
    | nil => rfl
    | cons v l =>
      simp only [List.cons_append,List.tail_cons,List.zip_cons_cons] at *
      rw [ih h]

lemma movers_extend {l : List (Config G)} {a a' : Config G}
    (h : l.getLast? = some a) {u : Fin n} {t : G.Strategy u}
    (he : a'.s = Function.update a.s u t) (hne : a.s u ≠ a'.s u) :
    cfgMovers (l ++ [a']) = insert u (cfgMovers l) := by
  classical
  unfold cfgMovers
  rw [zip_extend _ h]
  ext v
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,List.mem_append,
    List.mem_singleton,or_and_right,exists_or,exists_eq_left]
  by_cases hv : v = u
  · subst v; simp [hne]
  · simp [he,Function.update_of_ne hv,hv]

def charge (b p a : ℝ) (x : ℝ) := (p-a) * max (x-b) 0

lemma charge_nonneg (hd : 1 ≤ d) (x b : ℝ) : 0 ≤ charge b (pConst d) (alphaC d) x :=
  mul_nonneg (by linarith [pbound hd]) (le_max_right _ _)

lemma pay (hd : 1 ≤ d) {b x y z : ℝ} (hb : 0 ≤ b) (hy : 0 ≤ y) (hx : (alphaC d + 1/pConst d) * y < x)
    (hc : y ≤ b ∨ pConst d * y < x) (hz : x - alphaC d * y ≤ z) :
    charge b (pConst d) (alphaC d) y ≤ z := by
  have hp := ppos hd
  have hn := mul_nonneg (one_div_pos.mpr hp).le hy
  have hz' : 0 ≤ z := by linarith
  unfold charge
  rw [mul_max_of_nonneg _ _ (show 0 ≤ pConst d - alphaC d by linarith [pbound hd]),mul_zero]
  refine max_le ?_ hz'
  rcases hc with h|h
  · exact (mul_nonpos_of_nonneg_of_nonpos (by linarith [pbound hd]) (by linarith)).trans hz'
  · nlinarith [mul_nonneg (show 0 ≤ pConst d - alphaC d by linarith [pbound hd]) hb]

lemma sum_update (hd : 1 ≤ d) (f : Fin n → ℝ) (b y : ℝ) (u : Fin n) (R : Finset (Fin n)) :
    ∑ v ∈ R, charge b (pConst d) (alphaC d) (Function.update f u y v) ≤
      (∑ v ∈ R, charge b (pConst d) (alphaC d) (f v)) + charge b (pConst d) (alphaC d) y := by
  classical
  let ch := charge b (pConst d) (alphaC d)
  calc
    _ ≤ ∑ v ∈ R, (ch (f v) + if v = u then ch y else 0) := by
      refine Finset.sum_le_sum fun v _ => ?_
      by_cases h : v = u
      · subst v
        simp only [Function.update_self,if_true]
        exact le_add_of_nonneg_left (charge_nonneg hd _ _)
      · simp [Function.update_of_ne h,h,ch]
    _ ≤ _ := by
      rw [Finset.sum_add_distrib,Finset.sum_ite_eq']
      split
      · exact le_rfl
      · exact add_le_add le_rfl (charge_nonneg hd _ _)


abbrev Trail (G : Game n r) := List (Σ u : Fin n, G.Strategy u)
lemma last_mem {α : Type} {l : List α} {a : α} (h : l.getLast? = some a) : a ∈ l := by
  obtain ⟨k,rfl⟩ := List.getLast?_eq_some_iff.mp h; simp

lemma drop_floor {x y z B : ℝ} (hd : 1 ≤ d) (h : θ d * y < x)
    (hz : x - alphaC d * y ≤ z) (hb : B ≤ x) : B ≤ (alphaC d * pConst d+1) * z := by
  have hp := ppos hd
  have ha := apos d
  unfold θ at h
  have h' := mul_lt_mul_of_pos_left h hp
  field_simp at h
  have hh := mul_le_mul_of_nonneg_left hz (show 0 ≤ alphaC d * pConst d+1 by positivity)
  nlinarith [mul_lt_mul_of_pos_left h ha]

lemma prefix_data (hd : 1 ≤ d) (hG : CongestionApproxPNE.IsPolyGame d G)
    (hw : ∀ u, 1 ≤ G.demand u) (hcmin : 0 < cmin G)
    (l : List (Config G)) (c : Config G) (hl : l.IsChain (AlgStep G d m sinit))
    (hc : l.head? = some c) (hs : ∀ a ∈ l, a.phase = c.phase)
    (R : Finset (Fin n)) (hR : cfgMovers l ⊆ R) :
    ∃ a : Config G, l.getLast? = some a ∧ a.F = c.F ∧
      (∀ u ∉ cfgMovers l, c.s u = a.s u) ∧
      ((l.length:ℝ) - 1) * bnd G d m sinit (c.phase+1) ≤
        (alphaC d * pConst d + 1) * (partialPot G R c.s - partialPot G R a.s) ∧
      (c.phase ≠ 0 → (∀ u ∈ cfgMovers l, u ∉ c.F) ∧
        ∃ mv : Trail G, (mv.map Sigma.fst).toFinset = cfgMovers l ∧ (runCosts G c.s mv).1 = a.s ∧
          ∑ v ∈ R, charge (bnd G d m sinit c.phase) (pConst d) (alphaC d)
            ((runCosts G c.s mv).2 v) ≤ partialPot G R c.s - partialPot G R a.s) := by
  classical
  induction l using List.reverseRecOn with
  | nil => simp at hc
  | append_singleton l a ih =>
    by_cases he : l = []
    · subst l
      simp only [List.nil_append,List.head?_cons,Option.some.injEq] at hc
      subst a
      have hb := bpos hG hcmin sinit m c.phase
      refine ⟨c,rfl,rfl,fun u _ => rfl,by simp,fun h => ?_⟩
      exact ⟨by simp [cfgMovers],[],by simp [cfgMovers],rfl,
        by simp [runCosts,charge,max_eq_right (neg_nonpos.mpr hb.le)]⟩
    rw [List.head?_append_of_ne_nil _ he] at hc
    obtain ⟨hl',_,hb⟩ := List.isChain_append.mp hl
    let b := l.getLast he
    have hlast : l.getLast? = some b := List.getLast?_eq_getLast he
    have hba : AlgStep G d m sinit b a := hb b hlast a rfl
    have hbp := hs b (List.mem_append_left _ (last_mem hlast))
    have hap := hs a (by simp)
    obtain ⟨hf,u,t,hu,heq,hne,hlo,hi,hcond⟩ := move_data hd hG hcmin hba (hap.trans hbp.symm)
    have hmv := movers_extend hlast heq hne
    rw [hmv] at hR ⊢
    obtain ⟨huR,hR'⟩ := Finset.insert_subset_iff.mp hR
    obtain ⟨b',hb',hF,hout,hlen,hpos⟩ := ih hl' hc
      (fun y hy => hs y (List.mem_append_left _ hy)) hR'
    have eb : b' = b := Option.some.inj (hb'.symm.trans hlast)
    subst b'
    have hstep := lemma_6 G d hd hG hw u R huR b.s a.s (fun v hv => by
      rw [heq,Function.update_of_ne hv])
    refine ⟨a,by simp, hf.trans hF,?_,?_,fun h => ?_⟩
    · intro v hv
      simp only [Finset.mem_insert,not_or] at hv
      rw [hout v hv.2,heq,Function.update_of_ne hv.1]
    · rw [hbp] at hlo
      simp only [List.length_append,List.length_singleton,Nat.cast_add,Nat.cast_one]
      linarith [drop_floor hd hi hstep hlo]
    · obtain ⟨ha,mv,hmap,hmv',hsum⟩ := hpos h
      have hb0 : b.phase ≠ 0 := hbp.symm ▸ h
      refine ⟨?_,mv ++ [⟨u,t⟩],by simp [hmap],?_,?_⟩
      · intro v hv
        rcases Finset.mem_insert.mp hv with rfl|hv
        · rw [← hF]; exact hu hb0
        · exact ha v hv
      · unfold runCosts at hmv' ⊢
        simp only [List.foldl_append,List.foldl_cons,List.foldl_nil,hmv']
        exact heq.symm
      · have e : (runCosts G c.s (mv ++ [⟨u,t⟩])).2 =
            Function.update (runCosts G c.s mv).2 u (privateCost G a.s u) := by
          unfold runCosts at hmv' ⊢
          simp only [List.foldl_append,List.foldl_cons,List.foldl_nil,hmv',heq]
        rw [e]
        refine le_trans (sum_update hd _ _ _ _ _) ?_
        rw [← hbp]
        rw [← hbp] at hsum
        linarith [pay hd (bpos hG hcmin sinit m b.phase).le
          (hcmin.le.trans (private_low hG a.s u)) hi (hcond hb0) hstep]

lemma closed_phase {c0 c : Config G} (h : AlgStep G d m sinit c0 c)
    (he : c.phase = c0.phase + 1) {u : Fin n} (hu : u ∉ c.F)
    (hb : bnd G d m sinit c.phase ≤ privateCost G c.s u) :
    ¬ HasRhoMove G (θ d) c.s u := by
  intro hm
  cases h with
  | move0 _ _ _ _ _ _ => simp at he
  | end0 _ h => exact h u ⟨hb,hm⟩
  | moveI _ _ _ _ _ _ _ => simp at he
  | endI _ _ h =>
    simp only [Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and,not_or] at hu
    exact h u hu.1 (Or.inl ⟨hb,lt_of_not_ge (fun h => hu.2 ⟨hu.1,h⟩),hm⟩)

lemma estimate {a p F A Z D C S : ℝ} (ha : 0 < a) (hp : a ≤ p)
    (hF : (2*a+1)*a*F ≤ p)
    (hA : A ≤ a*(F*(C+D))) (hC : C ≤ Z) (hCD : 0 ≤ C+D)
    (hZ : Z ≤ a*S) (hpay : (p-a)*(S-D) ≤ A-Z) (hD : 0 ≤ D) : A ≤ p*D := by
  have h1 : (2*a+1)*A ≤ p*(Z+D) := by
    calc
      _ ≤ (2*a+1) * (a*(F*(C+D))) := by gcongr
      _ = ((2*a+1)*a*F)*(C+D) := by ring
      _ ≤ p*(C+D) := by gcongr
      _ ≤ _ := by have := ha.trans_le hp; gcongr
  have h2 : p*Z ≤ a*(A+p*D) := by
    linarith [mul_le_mul_of_nonneg_left hZ (sub_nonneg.mpr hp),
      mul_le_mul_of_nonneg_left hpay ha.le,mul_nonneg (sq_nonneg a) hD]
  apply le_of_mul_le_mul_left _ (show 0 < a+1 by positivity)
  linarith

lemma charge_lb (hd : 1 ≤ d) (b : ℝ) (hb : 0 ≤ b) (R : Finset (Fin n)) (f : Fin n → ℝ) :
    (pConst d - alphaC d) * ((∑ v ∈ R, f v) - (n:ℝ)*b) ≤
      ∑ v ∈ R, charge b (pConst d) (alphaC d) (f v) := by
  have hp : 0 ≤ pConst d - alphaC d := by linarith [pbound hd]
  unfold charge
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ hp
  calc
    _ ≤ ∑ v ∈ R, (f v - b) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      exact sub_le_sub_left (mul_le_mul_of_nonneg_right
        (by exact_mod_cast (Finset.card_le_univ R).trans_eq (Fintype.card_fin n)) hb) _
    _ ≤ _ := Finset.sum_le_sum fun _ _ => le_max_left _ _

lemma group_nn (hG : CongestionApproxPNE.IsPolyGame d G)
    (hcmin : 0 < cmin G) (R : Finset (Fin n)) (s : G.Profile) :
    0 ≤ groupCost G R s := Finset.sum_nonneg (fun u _ => hcmin.le.trans (private_low hG s u))

lemma key (hd : 1 ≤ d) (hG : CongestionApproxPNE.IsPolyGame d G)
    (hw : ∀ u, 1 ≤ G.demand u) (hcmin : 0 < cmin G)
    (l : List (Config G)) (c : Config G) (hl : PhasePrefix G d m sinit l)
    (hc : l.head? = some c) (hi : 1 ≤ c.phase) :
    partialPot G (cfgMovers l) c.s ≤ n * pConst d * bnd G d m sinit c.phase := by
  obtain ⟨z,rest,he,hbeg,hchain,hs⟩ := hl
  have ez : z = c := by simpa [he] using hc
  subst z
  obtain ⟨a,_,_,hout,_,hp⟩ := prefix_data hd hG hw hcmin l c hchain hc hs _ (Finset.Subset.refl _)
  obtain ⟨hun,mv,hmap,hstate,hsum⟩ := hp (by omega)
  have hZ := lemma_8 G d hd hG hw c.s mv
  rw [hmap,hstate] at hZ
  let R := cfgMovers l
  let b := bnd G d m sinit c.phase
  have hb : 0 ≤ b := (bpos hG hcmin _ _ _).le
  have hrel : ∀ u ∈ R, ∀ t : G.Strategy u,
      privateCost G c.s u ≤ θ d * privateCost G (Function.update c.s u t) u + b := by
    intro u hu t
    by_cases hlt : b ≤ privateCost G c.s u
    · rcases hbeg with hinit | ⟨c0,_,hstep,hend⟩
      · rw [hinit] at hi; simp at hi
      · have h := closed_phase hstep hend (hun _ hu) hlt
        exact (le_of_not_gt (fun hx => h ⟨t,hx⟩)).trans (le_add_of_nonneg_right hb)
    · exact (not_le.mp hlt).le.trans (le_add_of_nonneg_left
        (mul_nonneg (by linarith [theta_lb hd] : 0 ≤ θ d)
          (hcmin.le.trans (private_low hG _ _))))
  have hA := (lemma_5 G d hd hG hw R c.s).2.trans (mul_le_mul_of_nonneg_left
    (relaxed G d (θ d) hd (theta_lb hd) hG R c.s a.s b hb hrel hout) (apos d).le)
  have hD : 0 ≤ (n:ℝ)*b := by positivity
  have h := estimate (apos d) (by linarith [pbound hd]) (lemma_7 d hd).2 hA
    (lemma_5 G d hd hG hw R a.s).1 (add_nonneg (group_nn hG hcmin R a.s) hD) hZ
    ((charge_lb hd b hb R _).trans hsum) hD
  rw [mul_comm (n:ℝ),mul_assoc]
  exact h

end WC
end

open WC
theorem solution {n r : ℕ} (G : Game n r) (d m : ℕ) (sinit : G.Profile) (hd : 1 ≤ d)
    (hG : CongestionApproxPNE.IsPolyGame d G) (hw : ∀ u, 1 ≤ G.demand u) (hm : 1 ≤ m)
    (hcmin : 0 < cmin G) (hratio : cmax G sinit / cmin G ≤ gConst n d m ^ m)
    (l : List (Config G)) (c : Config G) (hl : PhasePrefix G d m sinit l) (hc : l.head? = some c)
    (hi : 1 ≤ c.phase) :
    partialPot G (cfgMovers l) c.s ≤ n * pConst d * bnd G d m sinit c.phase := by exact key hd hG hw hcmin l c hl hc hi
