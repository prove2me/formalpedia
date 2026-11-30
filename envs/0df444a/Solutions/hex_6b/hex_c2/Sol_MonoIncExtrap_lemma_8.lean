-- Prove2me | solution 1 for MonoIncExtrap.lemma_8
-- status  : ACCEPTED   (prove)
-- author  : @Helton
-- created : 2026-11-29T10:22:14.849151+00:00
-- url     : https://prove2.me/submissions/3c7ea3a9-7415-4efb-bac2-d4450b15e943

import Definitions.hex_64.hex_db.Def_MonoIncExtrap_Algorithm2
import Theorems.hex_a2.hex_e0.Thm_MonoIncExtrap_lemma_3
open InnerProductSpace ThreeOpSplitting.Convergence MonoIncExtrap

private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

private theorem rho_pos {n : ℕ} {B : E n → Set (E n)} {I : Alg2.Input (E n)} {z : E n}
    (h : Alg2.Standing B I z) (k : ℕ) : 0 < I.rho k :=
  mul_pos (by linarith [h.ρ0_ge]) (pow_pos (by linarith [h.ζ_gt]) _)

private theorem inner_gamma {n : ℕ} {I : Alg1.Input (E n)} {x γ N t}
    (hg : 0 < I.γ0) (hd : 0 < I.δ) (hx : Alg1.IsPrefix I x γ N t) :
    ∀ j ≤ t, 0 < γ j := by
  intro j
  induction j with
  | zero => simp [hx.γ_zero,hg]
  | succ j ih =>
    intro hj
    rw [hx.γ_succ j (by omega)]
    exact mul_pos (lt_min hg (mul_pos (inv_pos.mpr hd) (ih (by omega)))) (pow_pos hd _)

private theorem iterate_dom {n : ℕ} {B : E n → Set (E n)} {I : Alg2.Input (E n)} {v : E n}
    (h : Alg2.Standing B I v) {z c s} (hz : Alg2.IsPrefix I z c s) :
    ∀ j ≤ s, z j ∈ dom B := by
  intro j hj
  cases j with
  | zero => simpa [hz.z_zero] using h.z0_mem
  | succ j =>
    obtain ⟨x,γ,N,t,⟨ht,hx,_⟩,hnext,_⟩ := hz.inner j (by omega)
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
    have hg := inner_gamma (I := I.inner j (z j)) h.γ0_pos h.δ_pos hx (i+1) le_rfl
    rw [hnext, hx.x_succ i (by omega)]
    exact ⟨_,h.resolvent _ hg _⟩

private theorem inner_standing {n : ℕ} {B : E n → Set (E n)} {I : Alg2.Input (E n)} {v : E n}
    (h : Alg2.Standing B I v) {k : ℕ} {a w : E n} (ha : a ∈ dom B)
    (hw : IsResolventPoint (I.rho k) (sumOp I.F B) a w) : Alg1.Standing B (I.inner k a) w := by
  have hr := rho_pos h k
  have hi := inv_pos.mpr hr
  obtain ⟨bw,hbw,hew⟩ := hw
  refine ⟨mul_pos h.τ0_pos (pow_pos h.σ_pos _),h.γ0_pos,h.δ_pos,h.δ_lt_one,h.ν_pos,
    h.ν_le,h.η_nonneg,h.η_lt,ha,hi,?_,h.resolvent,?_⟩
  · refine ⟨h.assumption.maximal,h.assumption.dom_nonempty,?_,hi.le,?_,?_⟩
    · intro x hx y hy
      change 0 ≤ ⟪I.F x + _ - (I.F y + _), x-y⟫_ℝ
      rw [show I.F x + (I.rho k)⁻¹ • (x-a) - (I.F y + (I.rho k)⁻¹ • (y-a)) =
        (I.F x-I.F y) + (I.rho k)⁻¹ • (x-y) by module]
      rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
      exact add_nonneg (h.assumption.monotone _ hx _ hy) (mul_nonneg hi.le (sq_nonneg _))
    · rintro x hx y hy _ ⟨b,hb,rfl⟩ _ ⟨d,hd,rfl⟩
      have hm := h.assumption.strong x hx y hy _ ⟨b,hb,rfl⟩ _ ⟨d,hd,rfl⟩
      change _ ≤ ⟪(I.F x + (I.rho k)⁻¹ • (x-a) + b) - (I.F y + (I.rho k)⁻¹ • (y-a) + d),x-y⟫_ℝ
      rw [show _ - (I.F y + (I.rho k)⁻¹ • (y-a) + d) =
        ((I.F x + b) - (I.F y + d)) + (I.rho k)⁻¹ • (x-y) by module,
        inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
      change (I.rho k)⁻¹ * _ ≤ _
      linarith
    · intro K hK hc
      obtain ⟨L,hL,hlip⟩ := h.assumption.locally_lipschitz K hK hc
      refine ⟨L+(I.rho k)⁻¹,add_pos hL hi,?_⟩
      intro x hx y hy
      change ‖I.F x + _ - (I.F y + _)‖ ≤ _
      rw [show I.F x + (I.rho k)⁻¹ • (x-a) - (I.F y + (I.rho k)⁻¹ • (y-a)) =
        (I.F x-I.F y) + (I.rho k)⁻¹ • (x-y) by module]
      grw [norm_add_le, hlip x hx y hy]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hi, add_mul]
  · refine ⟨bw,hbw,?_⟩
    change (0 : E n) = I.F w + (I.rho k)⁻¹ • (w-a) + bw
    change (I.rho k)⁻¹ • (a-w) = I.F w + bw at hew
    linear_combination (norm := module) hew

private theorem resolvent_dist {n : ℕ} {B : E n → Set (E n)} (hm : IsMonotoneOp B)
    {g : ℝ} (hg : 0 < g) {u v x y : E n} (hx : g⁻¹ • (u-x) ∈ B x)
    (hy : g⁻¹ • (v-y) ∈ B y) : ‖x-y‖ ≤ ‖u-v‖ := by
  have h := mul_nonneg hg.le (hm _ _ _ _ hx hy)
  rw [← real_inner_smul_right, show g • (g⁻¹ • (u-x) - g⁻¹ • (v-y)) = (u-v) - (x-y) by
    match_scalars <;> field_simp <;> ring, inner_sub_right, real_inner_self_eq_norm_sq] at h
  have hc := real_inner_le_norm (x-y) (u-v)
  by_contra! hn
  nlinarith [mul_pos (sub_pos.mpr hn) ((norm_nonneg (u-v)).trans_lt hn)]

private theorem resolvent_exists {n : ℕ} {B : E n → Set (E n)} {I : Alg2.Input (E n)} {v : E n}
    (h : Alg2.Standing B I v) (ρ : ℝ) (hr : 0 < ρ) (z : E n) :
    ∃ w, IsResolventPoint ρ (sumOp I.F B) z w := by
  let R := 2 * ‖v-z‖
  let K := closure (dom B) ∩ Metric.closedBall v R
  have hck : IsClosed K := isClosed_closure.inter Metric.isClosed_closedBall
  have hcompact : IsCompact K := (isCompact_closedBall v R).of_isClosed_subset hck Set.inter_subset_right
  obtain ⟨L,hL,hLip⟩ := h.assumption.locally_lipschitz K Set.inter_subset_left hcompact
  let C := 1 + ρ*L
  have hC : 1 ≤ C := le_add_of_nonneg_right (mul_pos hr hL).le
  have hCp : 0 < C := by linarith
  let a := (C^2)⁻¹
  have ha : 0 < a := inv_pos.mpr (sq_pos_of_pos hCp)
  have ha1 : a ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg (C-1)] : 1 ≤ C^2)
  have hac : a*C^2 = 1 := inv_mul_cancel₀ (sq_pos_of_pos hCp).ne'
  let q := 1-a/2
  have hq : 0 ≤ q := by dsimp [q]; linarith
  let V := fun x : E n => x-z + ρ • I.F x
  let U := fun x : E n => x - a • V x
  let T := fun x : E n => I.J (a*ρ) (U x)
  have hg := mul_pos ha hr
  have dif (x y : E n) : V x-V y = (x-y) + ρ • (I.F x-I.F y) := by dsimp [V]; module
  have shrink (x : E n) (hx : x ∈ K) (y : E n) (hy : y ∈ K) : ‖U x-U y‖ ≤ q*‖x-y‖ := by
    have lip : ‖V x - V y‖ ≤ C*‖x-y‖ := by
      rw [dif]; grw [norm_add_le]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr]
      dsimp [C]; grw [hLip x hx y hy]; apply le_of_eq; ring
    have strong : ‖x-y‖^2 ≤ ⟪x-y,V x-V y⟫_ℝ := by
      rw [dif, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
        real_inner_comm (I.F x-I.F y) (x-y)]
      linarith [mul_nonneg hr.le (h.assumption.monotone x hx.1 y hy.1)]
    have eq : U x-U y = (x-y) - a • (V x-V y) := by dsimp [U]; module
    rw [eq]
    apply le_of_sq_le_sq _ (mul_nonneg hq (norm_nonneg _))
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_pos ha]
    have lsq := pow_le_pow_left₀ (norm_nonneg _) lip 2
    have hscaled := mul_le_mul_of_nonneg_left lsq (sq_nonneg a)
    have heq : a^2*C^2 = a := by linear_combination a*hac
    dsimp [q]
    nlinarith only [hscaled, mul_le_mul_of_nonneg_left strong ha.le,
      congrArg (fun s : ℝ => s*‖x-y‖^2) heq, sq_nonneg (a*‖x-y‖)]
  obtain ⟨b,hb,hs⟩ := h.solution
  have hv : v ∈ K := ⟨subset_closure (show v ∈ dom B from ⟨b,hb⟩), Metric.mem_closedBall_self (by dsimp [R]; positivity)⟩
  have center : ‖T v-v‖ ≤ a*‖v-z‖ := by
    let u := v-(a*ρ) • I.F v
    have hb' : (a*ρ)⁻¹ • (u-v) ∈ B v := by
      convert hb using 1
      have hbv : b = - I.F v := by linear_combination (norm := abel) -hs
      rw [hbv]; dsimp [u]; match_scalars <;> field_simp <;> ring
    have bound := resolvent_dist h.assumption.maximal.1 hg (h.resolvent _ hg (U v)) hb'
    have eq : U v-u = (-a) • (v-z) := by dsimp [U,V,u]; module
    simpa [eq, norm_smul, abs_of_pos ha] using bound
  have lipT (x : E n) (hx : x ∈ K) (y : E n) (hy : y ∈ K) : ‖T x-T y‖ ≤ q*‖x-y‖ :=
    (resolvent_dist h.assumption.maximal.1 hg (h.resolvent _ hg _) (h.resolvent _ hg _)).trans (shrink x hx y hy)
  have maps : Set.MapsTo T K K := by
    intro x hx
    refine ⟨subset_closure (show T x ∈ dom B from ⟨_,h.resolvent _ hg _⟩),?_⟩
    have hn : ‖x-v‖ ≤ R := by simpa [dist_eq_norm] using (Metric.mem_closedBall.mp hx.2)
    apply Metric.mem_closedBall.mpr
    rw [dist_eq_norm]
    have hbound := (norm_sub_le_norm_sub_add_norm_sub (T x) (T v) v).trans
      (add_le_add ((lipT x hx v hv).trans (mul_le_mul_of_nonneg_left hn hq)) center)
    exact hbound.trans (by dsimp [q,R]; linarith)
  have con : ContractingWith ⟨q,hq⟩ (maps.restrict T K K) := by
    constructor
    · change 1-a/2 < 1; linarith
    · apply LipschitzWith.of_dist_le_mul
      intro x y
      change dist (T (x : E n)) (T (y : E n)) ≤ q * dist (x : E n) (y : E n)
      simpa only [dist_eq_norm] using lipT x x.2 y y.2
  obtain ⟨w,_,hw,_,_⟩ := ContractingWith.exists_fixedPoint' hck.isComplete maps con hv (edist_ne_top v (T v))
  have mb := h.resolvent _ hg (U w)
  change T w = w at hw
  change (a*ρ)⁻¹ • (U w-T w) ∈ B (T w) at mb
  rw [hw] at mb
  refine ⟨w,_,mb,?_⟩
  dsimp [U,V]
  match_scalars <;> field_simp <;> ring

theorem solution {n : ℕ}
    {B : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin n))}
    {I : Alg2.Input (EuclideanSpace ℝ (Fin n))} {xstar : EuclideanSpace ℝ (Fin n)}
    (hI : Alg2.Standing B I xstar)
    {z : ℕ → EuclideanSpace ℝ (Fin n)} {c : ℕ → ℕ} {s : ℕ}
    (hz : Alg2.IsPrefix I z c s) {k : ℕ} (hk : k < s) :
    (∃ w, IsResolventPoint (I.rho k) (sumOp I.F B) (z k) w) ∧
    ∀ w, IsResolventPoint (I.rho k) (sumOp I.F B) (z k) w →
      ‖z (k + 1) - w‖ ≤ I.rho k * I.tau k := by
  have hr := rho_pos hI k
  refine ⟨resolvent_exists hI _ hr _,?_⟩
  intro w hw
  let J := I.inner k (z k)
  have hs : Alg1.Standing B J w := inner_standing hI (iterate_dom hI hz k (by omega)) hw
  obtain ⟨x,γ,N,t,⟨ht,hx,hstop⟩,he,_⟩ := hz.inner k hk
  have hg := inner_gamma hs.γ0_pos hs.δ_pos hx t le_rfl
  have hm := (MonoIncExtrap.lemma_3 hs hx ht).1
  obtain ⟨b,hb,_⟩ := hm
  obtain ⟨d,hd,_⟩ := hs.solution
  have hn := hs.assumption.strong _ ⟨b,hb⟩ _ ⟨d,hd⟩ _ (MonoIncExtrap.lemma_3 hs hx ht).1 _ hs.solution
  rw [sub_zero] at hn
  have eq : Alg1.vSeq J x γ t = J.stopVec (x (t-1)) (x t) (x (t+1)) (γ (t-1)) (γ t) := by
    simp only [Alg1.vSeq, Alg1.Delta, Alg1.betaSeq, Alg1.alphaSeq, Alg1.Input.stopVec, Nat.add_one_sub_one]
    match_scalars <;> field_simp <;> ring
  have hnrm : ‖Alg1.vSeq J x γ t‖ ≤ I.tau k := eq ▸ hstop
  have hprod := hn.trans ((real_inner_le_norm ..).trans (mul_le_mul_of_nonneg_right hnrm (norm_nonneg _)))
  change (I.rho k)⁻¹ * _ ≤ _ at hprod
  rw [inv_mul_le_iff₀ hr] at hprod
  rw [he]
  by_contra! hh
  have hpos : 0 < ‖x (t+1)-w‖ := (mul_pos hr (mul_pos hI.τ0_pos (pow_pos hI.σ_pos _))).trans hh
  nlinarith only [hprod,mul_pos (sub_pos.mpr hh) hpos]
