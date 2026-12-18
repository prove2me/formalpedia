-- Prove2me | solution 1 for AuctionDualityCert.lemma_6
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T02:44:32.861477+00:00
-- url     : https://prove2.me/submissions/369e5445-568d-44a1-ae77-a6ebe786ff6f

import Mathlib
import Definitions.hex_1b.hex_8b.Def_DSICCompComp_Supplement_FlowConservation
import Definitions.hex_85.hex_a9.Def_AuctionDualityCert_Lift

open DSICCompComp.Supplement AuctionDualityCert

namespace ADCCore

variable {n m : ℕ} (E : FiniteSetting n m)

theorem dev_some (v : (k : Fin n) → E.S k) (i : Fin n) (w : E.S i) :
    devProfile E v i (some w) = fun k => some (Function.update v i w k) := by
  funext k
  by_cases h : k = i
  · subst h; simp [devProfile]
  · simp [devProfile, Function.update_of_ne h]

/-- the involution `(v, u) ↦ (update v i u, v i)` -/
def swapEquiv (i : Fin n) : ((k : Fin n) → E.S k) × E.S i ≃ ((k : Fin n) → E.S k) × E.S i where
  toFun p := (Function.update p.1 i p.2, p.1 i)
  invFun p := (Function.update p.1 i p.2, p.1 i)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp

theorem sum_swap (i : Fin n) (G : ((k : Fin n) → E.S k) → E.S i → ℝ) :
    ∑ v : (k : Fin n) → E.S k, ∑ u : E.S i, G (Function.update v i u) (v i) =
      ∑ v : (k : Fin n) → E.S k, ∑ w : E.S i, G v w := by
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (swapEquiv E i) _ _ (fun p => rfl)

theorem jointPMF_pos (v : (k : Fin n) → E.S k) : 0 < jointPMF E v :=
  Finset.prod_pos (fun i _ => E.f_pos i (v i))

/-- utility of truthful bidder `i` at profile `v` -/
def util (sol : LPSolution E) (v : (k : Fin n) → E.S k) (i : Fin n) : ℝ :=
  ∑ j, sol.x (fun k => some (v k)) i j * (v i : Fin m → ℝ) j - sol.p (fun k => some (v k)) i

theorem lagr_i (sol : LPSolution E) (hx0 : ∀ v i j, sol.x (devProfile E v i none) i j = 0)
    (hp0 : ∀ v i, sol.p (devProfile E v i none) i = 0) (lam : DualVar E)
    (hFC : FlowConservation E lam) (i : Fin n) :
    ∑ v, ∑ w, lam i v w * dsicSlack E sol v i w =
      ∑ v, (jointPMF E v * ∑ j, sol.x (fun k => some (v k)) i j * virtualValue E lam v i j
        - jointPMF E v * sol.p (fun k => some (v k)) i) := by
  have h1 : ∀ v, ∑ w, lam i v w * dsicSlack E sol v i w =
      (∑ w, lam i v w) * util E sol v i - ∑ w : E.S i, lam i v (some w) *
        (∑ j, sol.x (fun k => some (Function.update v i w k)) i j * (v i : Fin m → ℝ) j
          - sol.p (fun k => some (Function.update v i w k)) i) := by
    intro v
    rw [Fintype.sum_option, Fintype.sum_option, add_mul, Finset.sum_mul]
    have hn : dsicSlack E sol v i none = util E sol v i := by
      simp [dsicSlack, hx0, hp0, util]
    have hs : ∀ w, dsicSlack E sol v i (some w) = util E sol v i -
        (∑ j, sol.x (fun k => some (Function.update v i w k)) i j * (v i : Fin m → ℝ) j
          - sol.p (fun k => some (Function.update v i w k)) i) := by
      intro w; simp only [dsicSlack, dev_some, util]
    rw [hn]
    simp only [hs, mul_sub, Finset.sum_sub_distrib]
    ring
  simp only [h1, Finset.sum_sub_distrib]
  have h2 := sum_swap E i (fun v w => lam i v (some w) *
        (∑ j, sol.x (fun k => some (Function.update v i w k)) i j * (v i : Fin m → ℝ) j
          - sol.p (fun k => some (Function.update v i w k)) i))
  simp only [Function.update_idem, Function.update_eq_self, Function.update_self] at h2
  rw [← h2, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun v _ => ?_)
  rw [hFC i v]
  have hf := (jointPMF_pos E v).ne'
  set X : Fin m → ℝ := fun j => sol.x (fun k => some (v k)) i j with hX
  set pp := sol.p (fun k => some (v k)) i with hpp
  set f := jointPMF E v with hfdef
  set la : E.S i → ℝ := fun u => lam i (Function.update v i u) (some (v i)) with hla
  have hS : ∑ j, X j * ∑ u, la u * ((u : Fin m → ℝ) j - (v i : Fin m → ℝ) j) =
      ∑ u, la u * (∑ j, X j * (u : Fin m → ℝ) j - ∑ j, X j * (v i : Fin m → ℝ) j) := by
    rw [show (∑ u, la u * (∑ j, X j * (u : Fin m → ℝ) j - ∑ j, X j * (v i : Fin m → ℝ) j)) =
        ∑ u, ∑ j, X j * (la u * ((u : Fin m → ℝ) j - (v i : Fin m → ℝ) j)) from
      Finset.sum_congr rfl (fun u _ => by
        rw [← Finset.sum_sub_distrib, Finset.mul_sum]
        exact Finset.sum_congr rfl (fun j _ => by ring))]
    simp only [Finset.mul_sum]
    exact Finset.sum_comm
  have hΦ : f * ∑ j, X j * virtualValue E lam v i j =
      f * ∑ j, X j * (v i : Fin m → ℝ) j -
        ∑ u, la u * (∑ j, X j * (u : Fin m → ℝ) j - ∑ j, X j * (v i : Fin m → ℝ) j) := by
    rw [← hS]
    have : ∀ j, X j * virtualValue E lam v i j = X j * (v i : Fin m → ℝ) j -
        f⁻¹ * (X j * ∑ u, la u * ((u : Fin m → ℝ) j - (v i : Fin m → ℝ) j)) := by
      intro j; simp only [virtualValue, hla, hfdef]; ring
    simp only [this]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, mul_sub, mul_inv_cancel_left₀ hf]
  have hutil : util E sol v i = ∑ j, X j * (v i : Fin m → ℝ) j - pp := rfl
  rw [hΦ, add_mul, Finset.sum_mul, add_sub_assoc, ← Finset.sum_sub_distrib, hutil]
  have : ∀ u, lam i (Function.update v i u) (some (v i)) * (∑ j, X j * (v i : Fin m → ℝ) j - pp) -
      lam i (Function.update v i u) (some (v i)) *
        (∑ j, sol.x (fun k => some (v k)) i j * (u : Fin m → ℝ) j - pp)
      = -(la u * (∑ j, X j * (u : Fin m → ℝ) j - ∑ j, X j * (v i : Fin m → ℝ) j)) := by
    intro u; simp only [hla, hX]; ring
  simp only [this, Finset.sum_neg_distrib]
  ring

/-- the Lagrangian identity: revenue + ∑ λ·slack = virtual welfare -/
theorem lagr_identity (sol : LPSolution E) (hx0 : ∀ v i j, sol.x (devProfile E v i none) i j = 0)
    (hp0 : ∀ v i, sol.p (devProfile E v i none) i = 0) (lam : DualVar E)
    (hFC : FlowConservation E lam) :
    lpRevenue E sol + ∑ i, ∑ v, ∑ w, lam i v w * dsicSlack E sol v i w =
      ∑ v, jointPMF E v * ∑ i, ∑ j, sol.x (fun k => some (v k)) i j * virtualValue E lam v i j := by
  simp only [lagr_i E sol hx0 hp0 lam hFC, lpRevenue]
  rw [Finset.sum_comm (γ := Fin n), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun v _ => ?_)
  rw [Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
  ring

theorem sum_mul_le_posMax {x a : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) (hs : ∑ i, x i ≤ 1) :
    ∑ i, x i * a i ≤ max 0 (⨆ i, a i) := by
  have hM : ∀ i, a i ≤ max 0 (⨆ i, a i) :=
    fun i => le_trans (le_ciSup (Finite.bddAbove_range _) i) (le_max_right _ _)
  calc ∑ i, x i * a i ≤ ∑ i, x i * max 0 (⨆ i, a i) :=
        Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hM i) (hx i))
    _ = (∑ i, x i) * max 0 (⨆ i, a i) := by rw [Finset.sum_mul]
    _ ≤ 1 * max 0 (⨆ i, a i) := mul_le_mul_of_nonneg_right hs (le_max_left _ _)
    _ = _ := one_mul _

theorem welfare_le_posMaxSum (X Φ : Fin n → Fin m → ℝ) (hx : ∀ i j, 0 ≤ X i j)
    (hs : ∀ j, ∑ i, X i j ≤ 1) :
    ∑ i, ∑ j, X i j * Φ i j ≤ posMaxSum Φ := by
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum (fun j _ => sum_mul_le_posMax (fun i => hx i j) (hs j))

/-- approximate Lagrangian bound: revenue ≤ virtual welfare + ∑ λ·e whenever -slack ≤ e -/
theorem rev_le_of_slack (sol : LPSolution E) (hx0 : ∀ v i j, sol.x (devProfile E v i none) i j = 0)
    (hp0 : ∀ v i, sol.p (devProfile E v i none) i = 0) (lam : DualVar E)
    (hnn : ∀ i v w, 0 ≤ lam i v w) (hFC : FlowConservation E lam)
    (e : (i : Fin n) → ((k : Fin n) → E.S k) → Option (E.S i) → ℝ)
    (he : ∀ i v w, - dsicSlack E sol v i w ≤ e i v w) :
    lpRevenue E sol ≤
      ∑ v, jointPMF E v * ∑ i, ∑ j, sol.x (fun k => some (v k)) i j * virtualValue E lam v i j
        + ∑ i, ∑ v, ∑ w, lam i v w * e i v w := by
  rw [← lagr_identity E sol hx0 hp0 lam hFC]
  have : - ∑ i, ∑ v, ∑ w, lam i v w * dsicSlack E sol v i w ≤ ∑ i, ∑ v, ∑ w, lam i v w * e i v w := by
    have h : ∑ i, ∑ v, ∑ w, lam i v w * (- dsicSlack E sol v i w) ≤
        ∑ i, ∑ v, ∑ w, lam i v w * e i v w := by
      gcongr with i _ v _ w _
      · exact hnn i v w
      · exact he i v w
    simp only [mul_neg, Finset.sum_neg_distrib] at h
    exact h
  linarith

theorem virtualWelfare_le_dualObjective (sol : LPSolution E) (h : InP E sol) (lam : DualVar E) :
    ∑ v, jointPMF E v * ∑ i, ∑ j, sol.x (fun k => some (v k)) i j * virtualValue E lam v i j ≤
      dualObjective E lam := by
  unfold dualObjective
  refine Finset.sum_le_sum (fun v _ => mul_le_mul_of_nonneg_left ?_ (jointPMF_pos E v).le)
  exact welfare_le_posMaxSum _ _ (fun i j => h.2.1 v i j) (fun j => h.1 v j)

theorem weak_duality (sol : LPSolution E) (h : InPPlus E sol) (lam : DualVar E)
    (hnn : ∀ i v w, 0 ≤ lam i v w) (hFC : FlowConservation E lam) :
    lpRevenue E sol ≤ dualObjective E lam := by
  have h1 := rev_le_of_slack E sol h.1.2.2.1 h.1.2.2.2 lam hnn hFC (fun _ _ _ => 0)
    (fun i v w => by have := h.2 v i w; linarith)
  simp only [mul_zero, Finset.sum_const_zero, add_zero] at h1
  exact h1.trans (virtualWelfare_le_dualObjective E sol h.1 lam)

/-- the trivial flow-conserving dual: all mass straight to the sink -/
noncomputable def sinkDual : DualVar E := fun _ v w =>
  match w with
  | none => jointPMF E v
  | some _ => 0

theorem sinkDual_nonneg : ∀ i v w, 0 ≤ sinkDual E i v w := by
  intro i v w; cases w <;> simp [sinkDual, (jointPMF_pos E v).le]

theorem sinkDual_fc : FlowConservation E (sinkDual E) := by
  intro i v; simp [sinkDual, Fintype.sum_option]

def zeroSol : LPSolution E := ⟨fun _ _ _ => 0, fun _ _ => 0⟩

theorem zeroSol_mem : InPPlus E (zeroSol E) := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩ <;> intros <;> simp [zeroSol, dsicSlack]

theorem revSet_bdd : BddAbove {r | ∃ sol : LPSolution E, InPPlus E sol ∧ lpRevenue E sol = r} := by
  refine ⟨dualObjective E (sinkDual E), ?_⟩
  rintro r ⟨sol, hs, rfl⟩
  exact weak_duality E sol hs _ (sinkDual_nonneg E) (sinkDual_fc E)

theorem le_discreteRev (sol : LPSolution E) (h : InPPlus E sol) : lpRevenue E sol ≤ discreteRev E :=
  le_csSup (revSet_bdd E) ⟨sol, h, rfl⟩

theorem discreteRev_le (B : ℝ) (h : ∀ sol : LPSolution E, InPPlus E sol → lpRevenue E sol ≤ B) :
    discreteRev E ≤ B :=
  csSup_le ⟨_, zeroSol E, zeroSol_mem E, rfl⟩ (by rintro r ⟨sol, hs, rfl⟩; exact h sol hs)

theorem discreteRev_le_dualObjective (lam : DualVar E) (hnn : ∀ i v w, 0 ≤ lam i v w)
    (hFC : FlowConservation E lam) : discreteRev E ≤ dualObjective E lam :=
  discreteRev_le E _ (fun sol hs => weak_duality E sol hs lam hnn hFC)

end ADCCore


open MeasureTheory Set AuctionDualityCert

namespace ADCGrid

theorem roundUp_bounds {Δ : ℝ} (hΔ : 0 < Δ) {x : ℝ} (hx : 0 ≤ x) :
    roundUp Δ x - Δ ≤ x ∧ x ≤ roundUp Δ x := by
  unfold roundUp
  set c := ⌈x / Δ⌉ with hc
  have h1 : x / Δ ≤ c := Int.le_ceil _
  have h2 : (c : ℝ) - 1 < x / Δ := by
    have := Int.ceil_lt_add_one (x / Δ); linarith
  rw [div_le_iff₀ hΔ] at h1
  rw [lt_div_iff₀ hΔ] at h2
  rcases le_total c 1 with h | h
  · rw [max_eq_left h]
    have : (c : ℝ) ≤ 1 := by exact_mod_cast h
    constructor <;> push_cast <;> nlinarith
  · rw [max_eq_right h]
    constructor <;> nlinarith

theorem roundUp_of_mem {Δ : ℝ} (hΔ : 0 < Δ) (k : ℕ) (hk : 1 ≤ k) {x : ℝ}
    (h1 : k * Δ - Δ < x) (h2 : x ≤ k * Δ) : roundUp Δ x = k * Δ := by
  unfold roundUp
  have hc : ⌈x / Δ⌉ = (k : ℤ) := by
    rw [Int.ceil_eq_iff]
    constructor
    · rw [lt_div_iff₀ hΔ]; push_cast; nlinarith
    · rw [div_le_iff₀ hΔ]; push_cast; linarith
  rw [hc, max_eq_right (by exact_mod_cast hk)]
  push_cast; ring

theorem roundUp_grid {Δ : ℝ} (hΔ : 0 < Δ) (ρ : ℕ) (hρ : 1 ≤ ρ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ ρ * Δ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ ρ ∧ roundUp Δ x = k * Δ := by
  set c := ⌈x / Δ⌉ with hc
  have h1 : x / Δ ≤ c := Int.le_ceil _
  have hc0 : 0 ≤ c := Int.ceil_nonneg (div_nonneg hx0 hΔ.le)
  have hcρ : c ≤ ρ := by
    rw [Int.ceil_le]; rw [div_le_iff₀ hΔ]; push_cast; linarith
  refine ⟨(max 1 c).toNat, ?_, ?_, ?_⟩
  · omega
  · omega
  · unfold roundUp
    rw [← hc]
    have : ((max 1 c).toNat : ℤ) = max 1 c := Int.toNat_of_nonneg (by omega)
    rw [show (((max 1 c).toNat : ℕ) : ℝ) = (((max 1 c).toNat : ℤ) : ℝ) by norm_cast, this]
    ring

variable {m : ℕ} {vmax : ℝ} {ρ : ℕ}

theorem grid_coord {t : Fin m → ℝ} (ht : t ∈ gridPts m vmax ρ) (j : Fin m) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ ρ ∧ t j = k * (vmax / ρ) := ht j

/-- the coordinate box squeeze of a per-bidder cell -/
theorem cell_squeeze (hv : 0 < vmax) (hρ : 1 ≤ ρ) {t : Fin m → ℝ} (ht : t ∈ gridPts m vmax ρ) :
    (Set.pi univ fun j => Ioc (t j - vmax / ρ) (t j)) ⊆ cell m vmax ρ t ∧
      cell m vmax ρ t ⊆ Set.pi univ fun j => Icc (t j - vmax / ρ) (t j) := by
  have hΔ : 0 < vmax / ρ := div_pos hv (by exact_mod_cast hρ)
  have hρΔ : (ρ : ℝ) * (vmax / ρ) = vmax := by
    field_simp
  constructor
  · intro u hu
    simp only [Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Ioc] at hu
    refine ⟨fun j => ?_, ?_⟩
    · obtain ⟨k, hk1, hkρ, hk⟩ := ht j
      have := hu j; rw [hk] at this
      have hkr : (k : ℝ) ≤ ρ := by exact_mod_cast hkρ
      have hk1r : (1 : ℝ) ≤ k := by exact_mod_cast hk1
      constructor <;> nlinarith [this.1, this.2]
    · funext j
      obtain ⟨k, hk1, hkρ, hk⟩ := ht j
      have := hu j; rw [hk] at this
      simp only [roundVec]; rw [hk]
      exact roundUp_of_mem hΔ k hk1 this.1 this.2
  · intro u hu
    simp only [Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Icc]
    intro j
    have h0 := (hu.1 j).1
    have hr := congrFun hu.2 j
    simp only [roundVec] at hr
    have := roundUp_bounds hΔ h0
    rw [hr] at this
    constructor <;> linarith [this.1, this.2]

theorem roundVec_mem_grid (hv : 0 < vmax) (hρ : 1 ≤ ρ) {u : Fin m → ℝ} (hu : u ∈ valSet m vmax) :
    roundVec (vmax / ρ) u ∈ gridPts m vmax ρ := by
  have hΔ : 0 < vmax / ρ := div_pos hv (by exact_mod_cast hρ)
  have hρΔ : (ρ : ℝ) * (vmax / ρ) = vmax := by field_simp
  intro j
  obtain ⟨k, hk1, hkρ, hk⟩ := roundUp_grid hΔ ρ hρ (hu j).1 (by rw [hρΔ]; exact (hu j).2)
  exact ⟨k, hk1, hkρ, hk⟩

theorem mem_cell_roundVec {u : Fin m → ℝ} (hu : u ∈ valSet m vmax) :
    u ∈ cell m vmax ρ (roundVec (vmax / ρ) u) := ⟨hu, rfl⟩

theorem measurable_roundUp (Δ : ℝ) : Measurable (roundUp Δ) := by
  have : roundUp Δ = (fun z : ℤ => Δ * ((max 1 z : ℤ) : ℝ)) ∘ (fun x : ℝ => ⌈x / Δ⌉) := rfl
  rw [this]
  exact (measurable_of_countable _).comp (Int.measurable_ceil.comp (measurable_id.div_const Δ))

theorem measurable_roundVec (Δ : ℝ) : Measurable (roundVec (m := m) Δ) :=
  measurable_pi_lambda _ (fun j => (measurable_roundUp Δ).comp (measurable_pi_apply j))

theorem measurableSet_valSet : MeasurableSet (valSet m vmax) := by
  have : valSet m vmax = Set.pi univ (fun _ => Icc 0 vmax) := by
    ext u; simp only [valSet, Set.mem_pi, Set.mem_univ, Set.mem_Icc, true_implies, Set.mem_setOf_eq]
  rw [this]; exact MeasurableSet.univ_pi (fun _ => measurableSet_Icc)

theorem measurableSet_cell (t : Fin m → ℝ) : MeasurableSet (cell m vmax ρ t) :=
  measurableSet_valSet.inter ((measurable_roundVec _) (measurableSet_singleton t))

theorem ae_eq_of_squeeze {α : Type*} [MeasurableSpace α] {μ : Measure α} {s t u : Set α}
    (hst : s ⊆ t) (htu : t ⊆ u) (hsu : s =ᵐ[μ] u) : t =ᵐ[μ] u := by
  rw [ae_eq_set] at hsu ⊢
  refine ⟨by rw [Set.diff_eq_empty.2 htu]; simp, measure_mono_null ?_ hsu.2⟩
  exact Set.diff_subset_diff_right hst

/-- a per-bidder cell is a.e. the closed box `[t - Δ, t]` -/
theorem cell_ae (hv : 0 < vmax) (hρ : 1 ≤ ρ) {t : Fin m → ℝ} (ht : t ∈ gridPts m vmax ρ) :
    cell m vmax ρ t =ᵐ[volume] Set.pi univ fun j => Icc (t j - vmax / ρ) (t j) := by
  obtain ⟨h1, h2⟩ := cell_squeeze hv hρ ht
  refine ae_eq_of_squeeze h1 h2 ?_
  rw [volume_pi]
  exact Measure.ae_eq_set_pi (fun j _ => Ioc_ae_eq_Icc)

theorem volume_cell (hv : 0 < vmax) (hρ : 1 ≤ ρ) {t : Fin m → ℝ} (ht : t ∈ gridPts m vmax ρ) :
    volume (cell m vmax ρ t) = ENNReal.ofReal (vmax / ρ) ^ m := by
  rw [measure_congr (cell_ae hv hρ ht), volume_pi_pi]
  simp [Real.volume_Icc]

theorem profileCell_eq_pi (n : ℕ) (w : Fin n → Fin m → ℝ) :
    profileCell n m vmax ρ w = Set.pi univ fun k => cell m vmax ρ (w k) := by
  ext v; simp [profileCell]

theorem profileCell_ae {n : ℕ} (hv : 0 < vmax) (hρ : 1 ≤ ρ) {w : Fin n → Fin m → ℝ}
    (hw : ∀ k, w k ∈ gridPts m vmax ρ) :
    profileCell n m vmax ρ w =ᵐ[volume]
      Set.pi univ fun k => Set.pi univ fun j => Icc (w k j - vmax / ρ) (w k j) := by
  rw [profileCell_eq_pi, volume_pi]
  exact Measure.ae_eq_set_pi (fun k _ => cell_ae hv hρ (hw k))

theorem measurableSet_profileCell {n : ℕ} (w : Fin n → Fin m → ℝ) :
    MeasurableSet (profileCell n m vmax ρ w) := by
  rw [profileCell_eq_pi]; exact MeasurableSet.univ_pi (fun k => measurableSet_cell _)

theorem volume_profileCell {n : ℕ} (hv : 0 < vmax) (hρ : 1 ≤ ρ) {w : Fin n → Fin m → ℝ}
    (hw : ∀ k, w k ∈ gridPts m vmax ρ) :
    volume (profileCell n m vmax ρ w) = (ENNReal.ofReal (vmax / ρ) ^ m) ^ n := by
  rw [profileCell_eq_pi, volume_pi_pi]
  simp [volume_cell hv hρ (hw _)]

section uniform
variable {n : ℕ}

theorem cellMass_uniform (M : ValueModel n m) (hU : IsUniform M) (hρ : 1 ≤ ρ) (i : Fin n)
    {t : Fin m → ℝ} (ht : t ∈ gridPts m M.vmax ρ) : cellMass M ρ i t = ((ρ : ℝ) ^ m)⁻¹ := by
  unfold cellMass
  have hv := M.vmax_pos
  have hc : ∫⁻ u in cell m M.vmax ρ t, ENNReal.ofReal (M.f i u) =
      ∫⁻ u in cell m M.vmax ρ t, ENNReal.ofReal ((M.vmax ^ m)⁻¹) :=
    setLIntegral_congr_fun (measurableSet_cell t) (fun u hu => by rw [hU i u hu.1])
  rw [hc, setLIntegral_const, volume_cell hv hρ ht, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)]
  have hρ' : (0 : ℝ) < ρ := by exact_mod_cast hρ
  rw [div_pow, ← mul_div_assoc, inv_mul_cancel₀ (by positivity), one_div]

theorem discretization_uniform (M : ValueModel n m) (hU : IsUniform M) (hρ : 1 ≤ ρ)
    (E : DSICCompComp.Supplement.FiniteSetting n m) (hE : IsDiscretization M ρ E) :
    (∀ i, (↑(E.S i) : Set (Fin m → ℝ)) = gridPts m M.vmax ρ) ∧
      ∀ i (t : E.S i), E.f i t = ((ρ : ℝ) ^ m)⁻¹ := by
  have hρ' : (0 : ℝ) < ρ := by exact_mod_cast hρ
  constructor
  · intro i
    rw [hE.1 i]
    ext t
    simp only [Set.mem_setOf_eq, and_iff_left_iff_imp]
    intro ht
    rw [cellMass_uniform M hU hρ i ht]; positivity
  · intro i t
    have ht : (t : Fin m → ℝ) ∈ gridPts m M.vmax ρ := by
      have := t.2; rw [← Finset.mem_coe, hE.1 i] at this; exact this.1
    rw [hE.2 i t, cellMass_uniform M hU hρ i ht]

end uniform

end ADCGrid


open DSICCompComp.Supplement AuctionDualityCert

namespace ADCT7

theorem sum_jointPMF {n m : ℕ} (E : FiniteSetting n m) :
    ∑ v : (k : Fin n) → E.S k, jointPMF E v = 1 := by
  unfold jointPMF
  rw [← Fintype.prod_sum]
  exact Finset.prod_eq_one (fun i _ => E.f_sum i)

section arith
variable {vmax : ℝ} {ρ K : ℕ}

theorem mesh_rel (hρ : 1 ≤ ρ) (hK : 1 ≤ K) :
    vmax / ρ = K * (vmax / ((K * ρ : ℕ) : ℝ)) := by
  have : (0 : ℝ) < ρ := by exact_mod_cast hρ
  have : (0 : ℝ) < K := by exact_mod_cast hK
  push_cast; field_simp

/-- a fine grid coordinate, decomposed against the coarse grid -/
theorem fine_coord (hv : 0 < vmax) (hρ : 1 ≤ ρ) (hK : 1 ≤ K) {b : ℕ} (hb1 : 1 ≤ b)
    (hb2 : b ≤ K * ρ) :
    ∃ a r : ℕ, 1 ≤ a ∧ a ≤ ρ ∧ r < K ∧
      roundUp (vmax / ρ) (b * (vmax / ((K * ρ : ℕ) : ℝ))) = a * (vmax / ρ) ∧
      (b : ℝ) * (vmax / ((K * ρ : ℕ) : ℝ)) = a * (vmax / ρ) - r * (vmax / ((K * ρ : ℕ) : ℝ)) := by
  set δ := vmax / ((K * ρ : ℕ) : ℝ) with hδ
  have hδpos : 0 < δ := by
    rw [hδ]; apply div_pos hv; exact_mod_cast Nat.mul_pos (by omega) (by omega)
  have hΔ : vmax / ρ = K * δ := mesh_rel hρ hK
  set q := (b - 1) / K
  set s := (b - 1) % K
  have hdm : K * q + s = b - 1 := Nat.div_add_mod (b - 1) K
  have hs : s < K := Nat.mod_lt _ (by omega)
  clear_value q s
  obtain ⟨X, hX⟩ : ∃ X, X = K * q := ⟨_, rfl⟩
  rw [← hX] at hdm
  have hqρ : q < ρ := by
    have h1 : K * q < K * ρ := by rw [← hX]; omega
    exact Nat.lt_of_mul_lt_mul_left h1
  refine ⟨q + 1, K - 1 - s, by omega, by omega, by omega, ?_, ?_⟩
  · have hb' : (b : ℝ) = K * q + s + 1 := by
      have : b = K * q + s + 1 := by rw [← hX]; omega
      rw [this]; push_cast; ring
    have hsK : (s : ℝ) + 1 ≤ K := by exact_mod_cast hs
    rw [hΔ]
    apply ADCGrid.roundUp_of_mem (by positivity) (q + 1) (by omega)
    · rw [hb']; push_cast; nlinarith
    · rw [hb']; push_cast; nlinarith
  · have hb' : (b : ℝ) = K * q + s + 1 := by
      have : b = K * q + s + 1 := by rw [← hX]; omega
      rw [this]; push_cast; ring
    rw [hΔ, hb', Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast; ring

/-- subtracting a fine offset from a coarse coordinate -/
theorem coarse_sub (hv : 0 < vmax) (hρ : 1 ≤ ρ) (hK : 1 ≤ K) {a r : ℕ} (ha1 : 1 ≤ a)
    (ha2 : a ≤ ρ) (hr : r < K) :
    (∃ c : ℕ, 1 ≤ c ∧ c ≤ K * ρ ∧
      (a : ℝ) * (vmax / ρ) - r * (vmax / ((K * ρ : ℕ) : ℝ)) = c * (vmax / ((K * ρ : ℕ) : ℝ))) ∧
      roundUp (vmax / ρ) ((a : ℝ) * (vmax / ρ) - r * (vmax / ((K * ρ : ℕ) : ℝ))) = a * (vmax / ρ) := by
  set δ := vmax / ((K * ρ : ℕ) : ℝ) with hδ
  have hδpos : 0 < δ := by
    rw [hδ]; apply div_pos hv; exact_mod_cast Nat.mul_pos (by omega) (by omega)
  have hΔ : vmax / ρ = K * δ := mesh_rel hρ hK
  have haK : K ≤ a * K := Nat.le_mul_of_pos_left K (by omega)
  have haK2 : a * K ≤ ρ * K := Nat.mul_le_mul_right K ha2
  refine ⟨⟨a * K - r, by omega, by rw [Nat.mul_comm K ρ]; omega, ?_⟩, ?_⟩
  · rw [hΔ, Nat.cast_sub (by omega)]; push_cast; ring
  · rw [hΔ]
    have hrK : (r : ℝ) + 1 ≤ K := by exact_mod_cast hr
    have hr0 : (0 : ℝ) ≤ r := by positivity
    apply ADCGrid.roundUp_of_mem (by positivity) a ha1 <;> nlinarith

variable {m : ℕ}

theorem fine_round (hv : 0 < vmax) (hρ : 1 ≤ ρ) (hK : 1 ≤ K) {x : Fin m → ℝ}
    (hx : x ∈ gridPts m vmax (K * ρ)) : roundVec (vmax / ρ) x ∈ gridPts m vmax ρ := by
  intro j
  obtain ⟨b, hb1, hb2, hb⟩ := hx j
  obtain ⟨a, r, ha1, ha2, hr, hR, -⟩ := fine_coord hv hρ hK hb1 hb2
  exact ⟨a, ha1, ha2, by simp only [roundVec]; rw [hb, hR]⟩

theorem fine_offset (hv : 0 < vmax) (hρ : 1 ≤ ρ) (hK : 1 ≤ K) {x : Fin m → ℝ}
    (hx : x ∈ gridPts m vmax (K * ρ)) (j : Fin m) :
    ∃ r : ℕ, r < K ∧ offsetVec (vmax / ρ) x j = r * (vmax / ((K * ρ : ℕ) : ℝ)) := by
  obtain ⟨b, hb1, hb2, hb⟩ := hx j
  obtain ⟨a, r, ha1, ha2, hr, hR, hy⟩ := fine_coord hv hρ hK hb1 hb2
  refine ⟨r, hr, ?_⟩
  simp only [offsetVec, roundVec, Pi.sub_apply]
  rw [hb, hR, hy]; ring

theorem offset_nonneg (hv : 0 < vmax) (hρ : 1 ≤ ρ) (hK : 1 ≤ K) {x : Fin m → ℝ}
    (hx : x ∈ gridPts m vmax (K * ρ)) (j : Fin m) : 0 ≤ offsetVec (vmax / ρ) x j := by
  obtain ⟨r, -, hr⟩ := fine_offset hv hρ hK hx j
  rw [hr]
  have : (0 : ℝ) < ((K * ρ : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos (by omega) (by omega)
  positivity

/-- the cousin of the fine point `x` in the coarse cell `c` -/
theorem cousin_spec (hv : 0 < vmax) (hρ : 1 ≤ ρ) (hK : 1 ≤ K) {x c : Fin m → ℝ}
    (hx : x ∈ gridPts m vmax (K * ρ)) (hc : c ∈ gridPts m vmax ρ) :
    c - offsetVec (vmax / ρ) x ∈ gridPts m vmax (K * ρ) ∧
      roundVec (vmax / ρ) (c - offsetVec (vmax / ρ) x) = c := by
  have key : ∀ j, ∃ a r : ℕ, 1 ≤ a ∧ a ≤ ρ ∧ r < K ∧ c j = a * (vmax / ρ) ∧
      offsetVec (vmax / ρ) x j = r * (vmax / ((K * ρ : ℕ) : ℝ)) := by
    intro j
    obtain ⟨a, ha1, ha2, ha⟩ := hc j
    obtain ⟨r, hr, hro⟩ := fine_offset hv hρ hK hx j
    exact ⟨a, r, ha1, ha2, hr, ha, hro⟩
  constructor
  · intro j
    obtain ⟨a, r, ha1, ha2, hr, ha, hro⟩ := key j
    obtain ⟨⟨c', h1, h2, h3⟩, -⟩ := coarse_sub hv hρ hK ha1 ha2 hr
    exact ⟨c', h1, h2, by simp only [Pi.sub_apply]; rw [ha, hro, h3]⟩
  · funext j
    obtain ⟨a, r, ha1, ha2, hr, ha, hro⟩ := key j
    obtain ⟨-, h4⟩ := coarse_sub hv hρ hK ha1 ha2 hr
    simp only [roundVec, Pi.sub_apply]; rw [ha, hro, h4]

end arith

section setting
variable {n m : ℕ} {vmax : ℝ} {ρ K : ℕ} {EC EF : FiniteSetting n m}

structure Hyp (vmax : ℝ) (ρ K : ℕ) (EC EF : FiniteSetting n m) : Prop where
  hv : 0 < vmax
  hρ : 1 ≤ ρ
  hK : 1 ≤ K
  memC : ∀ k (c : Fin m → ℝ), c ∈ EC.S k ↔ c ∈ gridPts m vmax ρ
  memF : ∀ k (c : Fin m → ℝ), c ∈ EF.S k ↔ c ∈ gridPts m vmax (K * ρ)
  fC : ∀ k (t : EC.S k), EC.f k t = ((ρ : ℝ) ^ m)⁻¹
  fF : ∀ k (t : EF.S k), EF.f k t = (((K * ρ : ℕ) : ℝ) ^ m)⁻¹

theorem hyp_of (M : ValueModel n m) (hU : IsUniform M) (hρ : 1 ≤ ρ) (hK : 2 ≤ K)
    (hEC : IsDiscretization M ρ EC) (hEF : IsDiscretization M (K * ρ) EF) :
    Hyp M.vmax ρ K EC EF := by
  obtain ⟨hC1, hC2⟩ := ADCGrid.discretization_uniform M hU hρ EC hEC
  obtain ⟨hF1, hF2⟩ := ADCGrid.discretization_uniform M hU (Nat.mul_pos (by omega) hρ) EF hEF
  refine ⟨M.vmax_pos, hρ, by omega, fun k c => ?_, fun k c => ?_, hC2, hF2⟩
  · rw [← Finset.mem_coe, hC1 k]
  · rw [← Finset.mem_coe, hF1 k]

variable (H : Hyp vmax ρ K EC EF)
include H

/-- the coarse parent of a fine type -/
noncomputable def Rk (k : Fin n) (x : EF.S k) : EC.S k :=
  ⟨roundVec (vmax / ρ) (x : Fin m → ℝ), (H.memC k (roundVec (vmax / ρ) (x : Fin m → ℝ))).2
    (fine_round H.hv H.hρ H.hK ((H.memF k (x : Fin m → ℝ)).1 x.2))⟩

/-- the cousin of `x` with parent `c` -/
noncomputable def cous (k : Fin n) (x : EF.S k) (c : EC.S k) : EF.S k :=
  ⟨(c : Fin m → ℝ) - offsetVec (vmax / ρ) (x : Fin m → ℝ),
    (H.memF k ((c : Fin m → ℝ) - offsetVec (vmax / ρ) (x : Fin m → ℝ))).2
      (cousin_spec H.hv H.hρ H.hK ((H.memF k (x : Fin m → ℝ)).1 x.2)
        ((H.memC k (c : Fin m → ℝ)).1 c.2)).1⟩

theorem Rk_cous (k : Fin n) (x : EF.S k) (c : EC.S k) : Rk H k (cous H k x c) = c :=
  Subtype.ext (cousin_spec H.hv H.hρ H.hK ((H.memF k _).1 x.2) ((H.memC k _).1 c.2)).2

theorem off_cous (k : Fin n) (x : EF.S k) (c : EC.S k) :
    offsetVec (vmax / ρ) (cous H k x c : Fin m → ℝ) = offsetVec (vmax / ρ) (x : Fin m → ℝ) := by
  have h := (cousin_spec H.hv H.hρ H.hK ((H.memF k _).1 x.2) ((H.memC k _).1 c.2)).2
  have h2 : (cous H k x c : Fin m → ℝ) = (c : Fin m → ℝ) - offsetVec (vmax / ρ) (x : Fin m → ℝ) := rfl
  conv_lhs => rw [offsetVec, h2, h]
  abel

theorem cous_Rk (k : Fin n) (x b : EF.S k)
    (hb : offsetVec (vmax / ρ) (b : Fin m → ℝ) = offsetVec (vmax / ρ) (x : Fin m → ℝ)) :
    cous H k x (Rk H k b) = b := by
  apply Subtype.ext
  show roundVec (vmax / ρ) (b : Fin m → ℝ) - offsetVec (vmax / ρ) (x : Fin m → ℝ) = b
  rw [← hb]; simp [offsetVec]

theorem cous_self (k : Fin n) (x : EF.S k) : cous H k x (Rk H k x) = x := cous_Rk H k x x rfl

/-- parent profile -/
noncomputable def Rp (v : (k : Fin n) → EF.S k) : (k : Fin n) → EC.S k := fun k => Rk H k (v k)

theorem Rp_update (v : (k : Fin n) → EF.S k) (i : Fin n) (b : EF.S i) :
    Rp H (Function.update v i b) = Function.update (Rp H v) i (Rk H i b) := by
  funext k
  by_cases hk : k = i
  · subst hk; simp [Rp]
  · simp [Rp, Function.update_of_ne hk]

theorem lift_none (lamC : DualVar EC) (i : Fin n) (v : (k : Fin n) → EF.S k) :
    liftDual (EF := EF) (vmax / ρ) K lamC i v none = lamC i (Rp H v) none / (K : ℝ) ^ (m * n) := by
  unfold liftDual
  have hall : ∀ k, roundVec (vmax / ρ) (v k : Fin m → ℝ) ∈ EC.S k := fun k => (Rk H k (v k)).2
  rw [dif_pos hall]
  rfl

theorem lift_some (lamC : DualVar EC) (i : Fin n) (v : (k : Fin n) → EF.S k) (b : EF.S i) :
    liftDual (EF := EF) (vmax / ρ) K lamC i v (some b) =
      if offsetVec (vmax / ρ) (b : Fin m → ℝ) = offsetVec (vmax / ρ) (v i : Fin m → ℝ) then
        lamC i (Rp H v) (some (Rk H i b)) / (K : ℝ) ^ (m * n) else 0 := by
  unfold liftDual
  have hall : ∀ k, roundVec (vmax / ρ) (v k : Fin m → ℝ) ∈ EC.S k := fun k => (Rk H k (v k)).2
  rw [dif_pos hall]
  dsimp only
  by_cases ho : offsetVec (vmax / ρ) (b : Fin m → ℝ) = offsetVec (vmax / ρ) (v i : Fin m → ℝ)
  · rw [dif_pos ⟨(Rk H i b).2, ho⟩, if_pos ho]; rfl
  · rw [dif_neg (fun h => ho h.2), if_neg ho]

theorem lift_nonneg (lamC : DualVar EC) (hnn : ∀ i v w, 0 ≤ lamC i v w) :
    ∀ i v w, 0 ≤ liftDual (EF := EF) (vmax / ρ) K lamC i v w := by
  intro i v w
  have hK : (0 : ℝ) < (K : ℝ) ^ (m * n) := by have := H.hK; positivity
  cases w with
  | none => rw [lift_none H]; exact div_nonneg (hnn _ _ _) hK.le
  | some b =>
    rw [lift_some H]; split_ifs
    · exact div_nonneg (hnn _ _ _) hK.le
    · exact le_rfl

theorem sum_cousin (i : Fin n) (x : EF.S i) (F : EF.S i → ℝ) :
    ∑ b : EF.S i, (if offsetVec (vmax / ρ) (b : Fin m → ℝ) = offsetVec (vmax / ρ) (x : Fin m → ℝ)
      then F b else 0) = ∑ u : EC.S i, F (cous H i x u) := by
  rw [← Finset.sum_filter]
  refine Finset.sum_nbij' (Rk H i) (cous H i x) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_ ?_
  · intro u _; simp [off_cous]
  · intro b hb; simp only [Finset.mem_filter] at hb; exact cous_Rk H i x b hb.2
  · intro u _; exact Rk_cous H i x u
  · intro b hb; simp only [Finset.mem_filter] at hb; rw [cous_Rk H i x b hb.2]

theorem jointPMF_rel (v : (k : Fin n) → EF.S k) :
    jointPMF EC (Rp H v) = (K : ℝ) ^ (m * n) * jointPMF EF v := by
  unfold jointPMF
  simp only [H.fC, H.fF, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have : (0 : ℝ) < ρ := by exact_mod_cast H.hρ
  have : (0 : ℝ) < K := by exact_mod_cast H.hK
  push_cast
  rw [mul_pow, mul_inv, mul_pow, pow_mul, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ (by positivity),
    one_pow, one_mul]

theorem lemma5 (lamC : DualVar EC) (hFC : FlowConservation EC lamC) :
    FlowConservation EF (liftDual (vmax / ρ) K lamC) := by
  intro i v
  have hK : (K : ℝ) ^ (m * n) ≠ 0 := by have := H.hK; positivity
  have hC := hFC i (Rp H v)
  rw [Fintype.sum_option] at hC ⊢
  rw [lift_none H]
  simp only [lift_some H (v := v)]
  rw [sum_cousin H i (v i)]
  have e1 : ∀ u ∈ (Finset.univ : Finset (EC.S i)),
      lamC i (Rp H v) (some (Rk H i (cous H i (v i) u))) / (K : ℝ) ^ (m * n) =
        lamC i (Rp H v) (some u) / (K : ℝ) ^ (m * n) := by
    intro u _; rw [Rk_cous H]
  rw [Finset.sum_congr rfl e1]
  have e2 : ∀ b : EF.S i, liftDual (EF := EF) (vmax / ρ) K lamC i (Function.update v i b)
      (some (v i)) = if offsetVec (vmax / ρ) (b : Fin m → ℝ) = offsetVec (vmax / ρ) (v i : Fin m → ℝ)
        then lamC i (Function.update (Rp H v) i (Rk H i b)) (some (Rp H v i)) / (K : ℝ) ^ (m * n)
        else 0 := by
    intro b
    rw [lift_some H, Function.update_self, Rp_update]
    by_cases ho : offsetVec (vmax / ρ) (b : Fin m → ℝ) = offsetVec (vmax / ρ) (v i : Fin m → ℝ)
    · rw [if_pos ho.symm, if_pos ho]; rfl
    · rw [if_neg (Ne.symm ho), if_neg ho]
  simp only [e2]
  rw [sum_cousin H i (v i)]
  have e3 : ∀ u ∈ (Finset.univ : Finset (EC.S i)),
      lamC i (Function.update (Rp H v) i (Rk H i (cous H i (v i) u))) (some (Rp H v i)) /
        (K : ℝ) ^ (m * n) = lamC i (Function.update (Rp H v) i u) (some (Rp H v i)) / (K : ℝ) ^ (m * n) := by
    intro u _; rw [Rk_cous H]
  rw [Finset.sum_congr rfl e3]
  rw [← Finset.sum_div, ← Finset.sum_div, ← add_div, hC, jointPMF_rel H]
  field_simp

theorem lemma6 (lamC : DualVar EC) (v : (k : Fin n) → EF.S k) (i : Fin n) (j : Fin m) :
    virtualValue EF (liftDual (vmax / ρ) K lamC) v i j =
      virtualValue EC lamC (Rp H v) i j - ((Rp H v i : Fin m → ℝ) j - (v i : Fin m → ℝ) j) := by
  have hK : (K : ℝ) ^ (m * n) ≠ 0 := by have := H.hK; positivity
  have hfF := (ADCCore.jointPMF_pos EF v).ne'
  unfold virtualValue
  have e2 : ∀ b : EF.S i, liftDual (EF := EF) (vmax / ρ) K lamC i (Function.update v i b)
      (some (v i)) * ((b : Fin m → ℝ) j - (v i : Fin m → ℝ) j) =
      if offsetVec (vmax / ρ) (b : Fin m → ℝ) = offsetVec (vmax / ρ) (v i : Fin m → ℝ)
        then lamC i (Function.update (Rp H v) i (Rk H i b)) (some (Rp H v i)) / (K : ℝ) ^ (m * n) *
          ((b : Fin m → ℝ) j - (v i : Fin m → ℝ) j)
        else 0 := by
    intro b
    rw [lift_some H, Function.update_self, Rp_update]
    by_cases ho : offsetVec (vmax / ρ) (b : Fin m → ℝ) = offsetVec (vmax / ρ) (v i : Fin m → ℝ)
    · rw [if_pos ho.symm, if_pos ho]; rfl
    · rw [if_neg (Ne.symm ho), if_neg ho, zero_mul]
  simp only [e2]
  rw [sum_cousin H i (v i)]
  have e4 : ∀ u ∈ (Finset.univ : Finset (EC.S i)),
      lamC i (Function.update (Rp H v) i (Rk H i (cous H i (v i) u))) (some (Rp H v i)) /
        (K : ℝ) ^ (m * n) * ((cous H i (v i) u : Fin m → ℝ) j - (v i : Fin m → ℝ) j) =
      lamC i (Function.update (Rp H v) i u) (some (Rp H v i)) /
        (K : ℝ) ^ (m * n) * ((cous H i (v i) u : Fin m → ℝ) j - (v i : Fin m → ℝ) j) := by
    intro u _; rw [Rk_cous H]
  rw [Finset.sum_congr rfl e4]
  have e3 : ∀ u : EC.S i, ((cous H i (v i) u : Fin m → ℝ) j - (v i : Fin m → ℝ) j) =
      (u : Fin m → ℝ) j - (Rp H v i : Fin m → ℝ) j := by
    intro u
    show (u : Fin m → ℝ) j - offsetVec (vmax / ρ) (v i : Fin m → ℝ) j - (v i : Fin m → ℝ) j =
      (u : Fin m → ℝ) j - roundVec (vmax / ρ) (v i : Fin m → ℝ) j
    simp only [offsetVec, Pi.sub_apply]; ring
  simp only [e3, jointPMF_rel H, div_mul_eq_mul_div]
  rw [← Finset.sum_div]
  field_simp
  ring

theorem lift_fc (lamC : DualVar EC) (hFC : FlowConservation EC lamC) :
    FlowConservation EF (liftDual (vmax / ρ) K lamC) := lemma5 H lamC hFC

/-- cousin profile: the cousin of `z` with parent profile `t` -/
noncomputable def cousP (z : (k : Fin n) → EF.S k) (t : (k : Fin n) → EC.S k) :
    (k : Fin n) → EF.S k := fun k => cous H k (z k) (t k)

theorem Rp_cousP (z : (k : Fin n) → EF.S k) (t : (k : Fin n) → EC.S k) :
    Rp H (cousP H z t) = t := funext fun k => Rk_cous H k (z k) (t k)

theorem cous_cous (k : Fin n) (x : EF.S k) (c c' : EC.S k) :
    cous H k (cous H k x c) c' = cous H k x c' := by
  apply Subtype.ext
  show (c' : Fin m → ℝ) - offsetVec (vmax / ρ) (cous H k x c : Fin m → ℝ) =
    (c' : Fin m → ℝ) - offsetVec (vmax / ρ) (x : Fin m → ℝ)
  rw [off_cous]

theorem cousP_cousP (z : (k : Fin n) → EF.S k) (t t' : (k : Fin n) → EC.S k) :
    cousP H (cousP H z t) t' = cousP H z t' := funext fun k => cous_cous H k (z k) (t k) (t' k)

theorem cousP_Rp (z : (k : Fin n) → EF.S k) : cousP H z (Rp H z) = z :=
  funext fun k => cous_self H k (z k)

theorem cousP_val (z : (k : Fin n) → EF.S k) (t : (k : Fin n) → EC.S k) (i : Fin n) (j : Fin m) :
    (cousP H z t i : Fin m → ℝ) j = (t i : Fin m → ℝ) j - offsetVec (vmax / ρ) (z i : Fin m → ℝ) j :=
  rfl

/-- the fiber of a coarse profile -/
noncomputable def fib (w : (k : Fin n) → EC.S k) : Finset ((k : Fin n) → EF.S k) :=
  Finset.univ.filter (fun v => Rp H v = w)

theorem card_fib_eq (w w' : (k : Fin n) → EC.S k) : (fib H w).card = (fib H w').card := by
  refine Finset.card_nbij' (fun v => cousP H v w') (fun v => cousP H v w) ?_ ?_ ?_ ?_
  · intro v _; simp [fib, Rp_cousP]
  · intro v _; simp [fib, Rp_cousP]
  · intro v hv; simp only [fib, Finset.mem_filter, Finset.coe_filter, Set.mem_setOf_eq] at hv
    dsimp only; rw [cousP_cousP, ← hv.2, cousP_Rp]
  · intro v hv; simp only [fib, Finset.mem_filter, Finset.coe_filter, Set.mem_setOf_eq] at hv
    dsimp only; rw [cousP_cousP, ← hv.2, cousP_Rp]

theorem jointPMF_C (t : (k : Fin n) → EC.S k) : jointPMF EC t = (((ρ : ℝ) ^ m)⁻¹) ^ n := by
  unfold jointPMF; simp only [H.fC, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem jointPMF_F (v : (k : Fin n) → EF.S k) :
    jointPMF EF v = ((((K * ρ : ℕ) : ℝ) ^ m)⁻¹) ^ n := by
  unfold jointPMF; simp only [H.fF, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem card_fib (w : (k : Fin n) → EC.S k) : ((fib H w).card : ℝ) = (K : ℝ) ^ (m * n) := by
  have hrel : (((ρ : ℝ) ^ m)⁻¹) ^ n = (K : ℝ) ^ (m * n) * ((((K * ρ : ℕ) : ℝ) ^ m)⁻¹) ^ n := by
    obtain v : (k : Fin n) → EF.S k := fun k => Classical.choice (by
      by_contra h; rw [not_nonempty_iff] at h; have := EF.f_sum k; simp at this)
    rw [← jointPMF_C H (Rp H v), ← jointPMF_F H v, jointPMF_rel H]
  set F0 := ((((K * ρ : ℕ) : ℝ) ^ m)⁻¹) ^ n
  set C0 := (((ρ : ℝ) ^ m)⁻¹) ^ n
  have hF0 : 0 < F0 := by have := H.hK; have := H.hρ; positivity
  have h1 := sum_jointPMF EF
  have h2 := sum_jointPMF EC
  rw [← Finset.sum_fiberwise (s := Finset.univ) (g := Rp H)] at h1
  simp only [jointPMF_F H, jointPMF_C H, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h1 h2
  have hc : ∀ w', ((Finset.univ.filter (fun v : (k : Fin n) → EF.S k => Rp H v = w')).card : ℝ) =
      (fib H w).card := fun w' => by rw [← card_fib_eq H w' w]; rfl
  simp only [hc, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h1
  have hW : (0 : ℝ) < Fintype.card ((k : Fin n) → EC.S k) := by
    rcases (Fintype.card ((k : Fin n) → EC.S k)).eq_zero_or_pos with h | h
    · rw [h] at h2; simp at h2
    · exact_mod_cast h
  have : ((fib H w).card : ℝ) * F0 = (K : ℝ) ^ (m * n) * F0 := by
    rw [← hrel]
    have := h1.trans h2.symm
    exact mul_left_cancel₀ hW.ne' this
  exact mul_right_cancel₀ hF0.ne' this

theorem dualObj_lift (lamC : DualVar EC) :
    dualObjective EF (liftDual (vmax / ρ) K lamC) =
      ∑ w : (k : Fin n) → EC.S k, jointPMF EC w *
        childAvg EF (vmax / ρ) (fun k => (w k : Fin m → ℝ))
          (fun v => posMaxSum fun i j =>
            virtualValue EC lamC w i j - ((w i : Fin m → ℝ) j - (v i : Fin m → ℝ) j)) := by
  have hK : (K : ℝ) ^ (m * n) ≠ 0 := by have := H.hK; positivity
  unfold dualObjective
  simp only [lemma6 H]
  rw [← Finset.sum_fiberwise (s := Finset.univ) (g := Rp H)]
  refine Finset.sum_congr rfl (fun w _ => ?_)
  have hfilt : (Finset.univ.filter fun v : (k : Fin n) → EF.S k =>
      ∀ k, roundVec (vmax / ρ) (v k : Fin m → ℝ) = (w k : Fin m → ℝ)) = fib H w := by
    ext v
    simp only [fib, Finset.mem_filter, Finset.mem_univ, true_and, funext_iff, Rp, Rk,
      Subtype.ext_iff]
  unfold childAvg
  rw [hfilt, card_fib H w, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun v hv => ?_)
  have hR : Rp H v = w := (Finset.mem_filter.1 hv).2
  subst hR
  rw [jointPMF_rel H]
  field_simp

theorem lift_bound (lamC : DualVar EC) (hnn : ∀ i v w, 0 ≤ lamC i v w)
    (hFC : FlowConservation EC lamC) :
    discreteRev EF ≤ dualObjective EF (liftDual (vmax / ρ) K lamC) :=
  ADCCore.discreteRev_le_dualObjective EF _ (lift_nonneg H lamC hnn) (lemma5 H lamC hFC)

section coupling
variable (z : (k : Fin n) → EF.S k)

/-- shift a coarse report profile to the cousins of `z` -/
noncomputable def shiftR (r : (k : Fin n) → Option (EC.S k)) : (k : Fin n) → Option (EF.S k) :=
  fun k => (r k).map (cous H k (z k))

/-- the coarse mechanism simulating the fine one at the cousins of `z` -/
noncomputable def solZ (solF : LPSolution EF) : LPSolution EC :=
  ⟨fun r => solF.x (shiftR H z r), fun r i => solF.p (shiftR H z r) i +
    ∑ j, solF.x (shiftR H z r) i j * offsetVec (vmax / ρ) (z i : Fin m → ℝ) j⟩

theorem shiftR_some (t : (k : Fin n) → EC.S k) :
    shiftR H z (fun k => some (t k)) = fun k => some (cousP H z t k) := rfl

theorem shiftR_dev (t : (k : Fin n) → EC.S k) (i : Fin n) (w : Option (EC.S i)) :
    shiftR H z (devProfile EC t i w) = devProfile EF (cousP H z t) i (w.map (cous H i (z i))) := by
  funext k
  by_cases hk : k = i
  · subst hk; simp [shiftR, devProfile]
  · simp [shiftR, devProfile, Function.update_of_ne hk, cousP]

theorem solZ_slack (solF : LPSolution EF) (t : (k : Fin n) → EC.S k) (i : Fin n)
    (w : Option (EC.S i)) :
    dsicSlack EC (solZ H z solF) t i w =
      dsicSlack EF solF (cousP H z t) i (w.map (cous H i (z i))) := by
  unfold dsicSlack
  simp only [solZ, shiftR_some, shiftR_dev, cousP_val, mul_sub, Finset.sum_sub_distrib]
  ring

theorem solZ_mem (solF : LPSolution EF) (hF : InPPlus EF solF) : InPPlus EC (solZ H z solF) := by
  obtain ⟨⟨h1, h2, h3, h4⟩, h5⟩ := hF
  refine ⟨⟨fun t j => h1 (cousP H z t) j, fun t i j => h2 (cousP H z t) i j, fun t i j => ?_,
    fun t i => ?_⟩, fun t i w => ?_⟩
  · show solF.x (shiftR H z (devProfile EC t i none)) i j = 0
    rw [shiftR_dev]; exact h3 _ i j
  · show solF.p (shiftR H z (devProfile EC t i none)) i +
      ∑ j, solF.x (shiftR H z (devProfile EC t i none)) i j * offsetVec (vmax / ρ) (z i : Fin m → ℝ) j = 0
    rw [shiftR_dev]; simp [h3, h4]
  · rw [solZ_slack]; exact h5 _ i _

theorem solZ_rev (solF : LPSolution EF) (hF : InP EF solF) :
    ∑ t : (k : Fin n) → EC.S k, jointPMF EC t * ∑ i, solF.p (fun k => some (cousP H z t k)) i ≤
      lpRevenue EC (solZ H z solF) := by
  unfold lpRevenue
  refine Finset.sum_le_sum (fun t _ => mul_le_mul_of_nonneg_left ?_ (ADCCore.jointPMF_pos EC t).le)
  refine Finset.sum_le_sum (fun i _ => ?_)
  show _ ≤ solF.p (shiftR H z (fun k => some (t k))) i +
    ∑ j, solF.x (shiftR H z (fun k => some (t k))) i j * offsetVec (vmax / ρ) (z i : Fin m → ℝ) j
  rw [shiftR_some]
  have : 0 ≤ ∑ j, solF.x (fun k => some (cousP H z t k)) i j * offsetVec (vmax / ρ) (z i : Fin m → ℝ) j :=
    Finset.sum_nonneg (fun j _ => mul_nonneg (hF.2.1 _ i j)
      (offset_nonneg H.hv H.hρ H.hK ((H.memF i _).1 (z i).2) j))
  linarith

end coupling

theorem rev_mono : discreteRev EF ≤ discreteRev EC := by
  have hK : (0 : ℝ) < (K : ℝ) ^ (m * n) := by have := H.hK; positivity
  refine ADCCore.discreteRev_le EF _ (fun solF hF => ?_)
  obtain w0 : (k : Fin n) → EC.S k := fun k => Classical.choice (by
    by_contra h; rw [not_nonempty_iff] at h; have := EC.f_sum k; simp at this)
  have hz : ∀ z ∈ fib H w0, ∑ t : (k : Fin n) → EC.S k,
      jointPMF EC t * ∑ i, solF.p (fun k => some (cousP H z t k)) i ≤ discreteRev EC :=
    fun z _ => (solZ_rev H z solF hF.1).trans (ADCCore.le_discreteRev EC _ (solZ_mem H z solF hF))
  have hsum := Finset.sum_le_sum hz
  rw [Finset.sum_const, nsmul_eq_mul, card_fib H w0] at hsum
  -- reindex the left side
  have hre : ∑ z ∈ fib H w0, ∑ t : (k : Fin n) → EC.S k,
      jointPMF EC t * ∑ i, solF.p (fun k => some (cousP H z t k)) i =
      ∑ v : (k : Fin n) → EF.S k, jointPMF EC (Rp H v) * ∑ i, solF.p (fun k => some (v k)) i := by
    rw [← Finset.sum_product']
    refine Finset.sum_nbij' (fun p => cousP H p.1 p.2) (fun v => (cousP H v w0, Rp H v))
      (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_ ?_
    · intro v _; simp [fib, Rp_cousP]
    · intro p hp
      simp only [Finset.mem_product, fib, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.coe_product, Finset.coe_filter, Set.mem_prod, Set.mem_setOf_eq, Finset.coe_univ,
        Set.mem_univ, and_true] at hp
      rw [cousP_cousP, Rp_cousP, ← hp, cousP_Rp]
    · intro v _; rw [cousP_cousP, cousP_Rp]
    · intro p _; rw [Rp_cousP]
  rw [hre] at hsum
  have hL : ∑ v : (k : Fin n) → EF.S k, jointPMF EC (Rp H v) * ∑ i, solF.p (fun k => some (v k)) i =
      (K : ℝ) ^ (m * n) * lpRevenue EF solF := by
    unfold lpRevenue; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun v _ => by rw [jointPMF_rel H]; ring)
  rw [hL] at hsum
  exact le_of_mul_le_mul_left hsum hK

end setting



end ADCT7

open DSICCompComp.Supplement AuctionDualityCert

theorem solution {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (M : ValueModel n m) (hU : IsUniform M)
    (ρ K : ℕ) (hρ : 1 ≤ ρ) (hK : 2 ≤ K) (EC EF : FiniteSetting n m)
    (hEC : IsDiscretization M ρ EC) (hEF : IsDiscretization M (K * ρ) EF)
    (lamC : DualVar EC) (hnn : ∀ i v w, 0 ≤ lamC i v w) (hFC : FlowConservation EC lamC) :
    ∀ (v : (k : Fin n) → EF.S k) (w : (k : Fin n) → EC.S k),
      (∀ k, (w k : Fin m → ℝ) = roundVec (M.vmax / ρ) (v k : Fin m → ℝ)) →
        ∀ i j,
          virtualValue EF (liftDual (M.vmax / ρ) K lamC) v i j =
              virtualValue EC lamC w i j - ((w i : Fin m → ℝ) j - (v i : Fin m → ℝ) j) ∧
            virtualValue EF (liftDual (M.vmax / ρ) K lamC) v i j ≤ virtualValue EC lamC w i j := by
  have H := ADCT7.hyp_of M hU hρ hK hEC hEF
  intro v w hw i j
  have hwv : w = ADCT7.Rp H v := funext fun k => Subtype.ext (hw k)
  subst hwv
  have e := ADCT7.lemma6 H lamC v i j
  refine ⟨e, ?_⟩
  rw [e]
  have h0 := ADCT7.offset_nonneg H.hv H.hρ H.hK ((H.memF i _).1 (v i).2) j
  have : ((ADCT7.Rp H v i : Fin m → ℝ) j - (v i : Fin m → ℝ) j) =
      offsetVec (M.vmax / ρ) (v i : Fin m → ℝ) j := rfl
  linarith
