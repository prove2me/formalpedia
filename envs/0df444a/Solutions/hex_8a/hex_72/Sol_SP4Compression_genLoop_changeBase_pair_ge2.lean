-- Prove2me | solution 1 for SP4Compression.genLoop_changeBase_pair_ge2
-- status  : ACCEPTED   (prove)
-- author  : @loader3229
-- created : 2026-12-13T09:56:09.086744+00:00
-- url     : https://prove2.me/submissions/c48d9df3-43e2-40d3-8210-6e6aa9483b02

import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open scoped Topology unitInterval

universe v

namespace CollarImpl

variable {Y : Type*} [TopologicalSpace Y]

noncomputable section

variable (n : ℕ) [Nonempty (Fin n)] (y y' : Y)

def vec (x : I^(Fin n)) : (Fin n → ℝ) := fun i => 2 * (x i : ℝ) - 1

def rho (x : I^(Fin n)) : ℝ := ‖vec n x‖

lemma rho_nonneg (x : I^(Fin n)) : 0 ≤ rho n x := norm_nonneg _

lemma rho_le_one (x : I^(Fin n)) : rho n x ≤ 1 := by
  rw [rho, pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  change |2 * (x i : ℝ) - 1| ≤ 1
  have h0 : (0 : ℝ) ≤ (x i : ℝ) := (x i).property.1
  have h1 : (x i : ℝ) ≤ 1 := (x i).property.2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

lemma continuous_rho : Continuous (rho n) := by
  change Continuous (fun x : I^(Fin n) => ‖(fun i : Fin n => 2 * (x i : ℝ) - 1)‖)
  fun_prop

def delta : ℝ := (1 : ℝ) / 4

lemma delta_pos : 0 < delta := by norm_num [delta]
lemma delta_lt_one : delta < 1 := by norm_num [delta]

def coeff (x : I^(Fin n)) : ℝ := 1 / (2 * max (rho n x) delta)

lemma coeff_nonneg (x : I^(Fin n)) : 0 ≤ coeff n x := by
  unfold coeff
  exact div_nonneg zero_le_one (mul_nonneg (by norm_num)
    (le_max_of_le_right delta_pos.le))

def phiVal (x : I^(Fin n)) (i : Fin n) : ℝ :=
  (1 / 2 : ℝ) + coeff n x * vec n x i

lemma phiVal_mem (x : I^(Fin n)) (i : Fin n) : phiVal n x i ∈ Set.Icc (0 : ℝ) 1 := by
  have hcomp := norm_le_pi_norm (vec n x) i
  have hvecabs : |vec n x i| ≤ rho n x := by
    calc
      |vec n x i| = ‖vec n x i‖ := by rw [Real.norm_eq_abs]
      _ ≤ ‖vec n x‖ := hcomp
      _ = rho n x := rfl
  have hcoeff_nonneg := coeff_nonneg n x
  have hscaled : |coeff n x * vec n x i| ≤ (1 / 2 : ℝ) := by
    rw [abs_mul, abs_of_nonneg hcoeff_nonneg]
    have hmul := mul_le_mul_of_nonneg_left hvecabs hcoeff_nonneg
    have hden : 0 < 2 * max (rho n x) delta :=
      mul_pos (by norm_num) (lt_of_lt_of_le delta_pos (le_max_right _ _))
    have hcoeffrho : coeff n x * rho n x = rho n x / (2 * max (rho n x) delta) := by
      unfold coeff
      ring
    have hlehalf : rho n x / (2 * max (rho n x) delta) ≤ (1 / 2 : ℝ) := by
      rw [div_le_iff₀ hden]
      nlinarith [le_max_left (rho n x) delta]
    rw [hcoeffrho] at hmul
    exact hmul.trans hlehalf
  rcases abs_le.mp hscaled with ⟨hlo, hhi⟩
  constructor <;> dsimp [phiVal] <;> nlinarith

def phi (x : I^(Fin n)) : I^(Fin n) :=
  fun i => ⟨phiVal n x i, phiVal_mem n x i⟩

lemma continuous_phi : Continuous (phi n) := by
  refine continuous_pi fun i => ?_
  change Continuous (fun x : I^(Fin n) => (⟨phiVal n x i, phiVal_mem n x i⟩ : I))
  have hden : Continuous (fun x : I^(Fin n) => 2 * max (rho n x) delta) := by
    exact continuous_const.mul ((continuous_rho n).max continuous_const)
  have hden_ne : ∀ x : I^(Fin n), 2 * max (rho n x) delta ≠ 0 := by
    intro x
    exact (mul_pos (by norm_num) (lt_of_lt_of_le delta_pos (le_max_right _ _))).ne'
  have hcoeff : Continuous (fun x : I^(Fin n) => 1 / (2 * max (rho n x) delta)) :=
    continuous_const.div hden hden_ne
  have hveci : Continuous (fun x : I^(Fin n) => 2 * (x i : ℝ) - 1) := by fun_prop
  exact (by
    dsimp [phiVal, coeff]
    exact continuous_const.add (hcoeff.mul hveci) : Continuous (fun x : I^(Fin n) => phiVal n x i)).subtype_mk _

lemma phi_boundary_of_rho_eq_delta {x : I^(Fin n)} (hx : rho n x = delta) :
    Cube.boundary (Fin n) (phi n x) := by
  have hvec : vec n (phi n x) = (1 / delta) • vec n x := by
    funext i
    simp [vec, phi, phiVal, coeff, max_eq_right (le_of_eq hx)]
    field_simp [delta_pos.ne']
    ring
  have hnorm : ‖vec n (phi n x)‖ = 1 := by
    rw [hvec, norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr delta_pos)]
    rw [show ‖vec n x‖ = rho n x by rfl, hx]
    norm_num [delta]
  rcases (IsGreatest.pi_norm (vec n (phi n x))).1 with ⟨i, hi⟩
  have habs : |vec n (phi n x) i| = 1 := by
    simpa [Real.norm_eq_abs, hnorm] using hi
  refine ⟨i, ?_⟩
  rcases eq_or_eq_neg_of_abs_eq habs with h | h
  · right
    apply Subtype.ext
    change (phi n x i : ℝ) = (1 : ℝ)
    change 2 * (phi n x i : ℝ) - 1 = 1 at h
    linarith
  · left
    apply Subtype.ext
    change (phi n x i : ℝ) = (0 : ℝ)
    change 2 * (phi n x i : ℝ) - 1 = -1 at h
    linarith

def collar (q : Path y' y) (x : I^(Fin n)) : Y :=
  q ⟨min ((1 - rho n x) / (1 - delta)) 1, by
    constructor
    · exact le_min (div_nonneg (sub_nonneg.mpr (rho_le_one n x))
        (by linarith [delta_lt_one])) zero_le_one
    · exact min_le_right _ _⟩

lemma continuous_collar (q : Path y' y) : Continuous (collar n y y' q) := by
  unfold collar
  exact q.continuous.comp ((((continuous_const.sub (continuous_rho n)).div_const
    (1 - delta)).min continuous_const).subtype_mk _)

lemma collar_eq_one_of_rho_eq_delta (q : Path y' y) {x : I^(Fin n)}
    (hx : rho n x = delta) : collar n y y' q x = y := by
  unfold collar
  let t : I := ⟨min ((1 - rho n x) / (1 - delta)) 1, by
    constructor
    · exact le_min (div_nonneg (sub_nonneg.mpr (rho_le_one n x))
        (by linarith [delta_lt_one])) zero_le_one
    · exact min_le_right _ _⟩
  change q t = y
  have ht : t = (1 : I) := by
    apply Subtype.ext
    dsimp [t]
    rw [hx]
    norm_num [delta]
  rw [ht]
  exact q.target

lemma collar_eq_zero_of_boundary (q : Path y' y) {x : I^(Fin n)}
    (hx : Cube.boundary (Fin n) x) : collar n y y' q x = y' := by
  have hr : rho n x = 1 := by
    rcases hx with ⟨i, hi | hi⟩
    · have hvec : vec n x i = -1 := by norm_num [vec, hi]
      have hle := norm_le_pi_norm (vec n x) i
      rw [hvec, norm_neg, norm_one] at hle
      exact le_antisymm (rho_le_one n x) hle
    · have hvec : vec n x i = 1 := by norm_num [vec, hi]
      have hle := norm_le_pi_norm (vec n x) i
      rw [hvec, norm_one] at hle
      exact le_antisymm (rho_le_one n x) hle
  unfold collar
  let t : I := ⟨min ((1 - rho n x) / (1 - delta)) 1, by
    constructor
    · exact le_min (div_nonneg (sub_nonneg.mpr (rho_le_one n x))
        (by linarith [delta_lt_one])) zero_le_one
    · exact min_le_right _ _⟩
  change q t = y'
  have ht : t = (0 : I) := by
    apply Subtype.ext
    dsimp [t]
    rw [hr]
    norm_num
  rw [ht]
  exact q.source

def collarMap (q : Path y' y) (g : GenLoop (Fin n) Y y) : GenLoop (Fin n) Y y' :=
  ⟨⟨fun x => if delta ≤ rho n x then collar n y y' q x else g (phi n x), by
      refine Continuous.if ?_ (continuous_collar n y y' q) ?_
      · intro x hx
        have hrho : rho n x = delta :=
          (frontier_le_subset_eq continuous_const (continuous_rho n) hx).symm
        rw [collar_eq_one_of_rho_eq_delta n y y' q hrho]
        exact (g.property _ (phi_boundary_of_rho_eq_delta n hrho)).symm
      · exact g.1.continuous.comp (continuous_phi n)⟩,
    by
      intro x hx
      have hge : delta ≤ rho n x := by
        have hr : rho n x = 1 := by
          rcases hx with ⟨i, hi | hi⟩
          · have hvec : vec n x i = -1 := by norm_num [vec, hi]
            have hle := norm_le_pi_norm (vec n x) i
            rw [hvec, norm_neg, norm_one] at hle
            exact le_antisymm (rho_le_one n x) hle
          · have hvec : vec n x i = 1 := by norm_num [vec, hi]
            have hle := norm_le_pi_norm (vec n x) i
            rw [hvec, norm_one] at hle
            exact le_antisymm (rho_le_one n x) hle
        linarith [delta_lt_one]
      change (if delta ≤ rho n x then collar n y y' q x else g (phi n x)) = y'
      rw [if_pos hge]
      exact collar_eq_zero_of_boundary n y y' q hx⟩



lemma collarMap_preserves_homotopic (q : Path y' y) (g g' : GenLoop (Fin n) Y y)
    (H : GenLoop.Homotopic g g') : GenLoop.Homotopic (collarMap n y y' q g) (collarMap n y y' q g') := by
  -- H is a rel-boundary homotopy between g.1 and g'.1
  rcases H with ⟨H⟩
  -- H : g.1.HomotopyRel g'.1 (Cube.boundary (Fin n))
  let K : C(I × I^(Fin n), Y) :=
    ⟨fun p => if delta ≤ rho n p.2 then collar n y y' q p.2 else H (p.1, phi n p.2), by
      refine Continuous.if ?_ ?_ ?_
      · intro p hp
        -- hp : p ∈ frontier {p | delta ≤ rho n p.2}; show two branches agree
        have hc : Continuous fun p : I × I^(Fin n) => rho n p.2 := (continuous_rho n).comp continuous_snd
        have hr : rho n p.2 = delta :=
          (frontier_le_subset_eq continuous_const hc hp).symm
        rw [collar_eq_one_of_rho_eq_delta n y y' q hr]
        -- show H (p.1, phi n p.2) = y
        have hb : Cube.boundary (Fin n) (phi n p.2) := phi_boundary_of_rho_eq_delta n hr
        have hp' := H.prop p.1 (phi n p.2) hb
        -- hp' : H (p.1, phi n p.2) = g.1 (phi n p.2) = y
        exact (hp'.trans (g.property _ hb)).symm
      · exact (continuous_collar n y y' q).comp continuous_snd
      · exact H.continuous.comp (continuous_fst.prodMk ((continuous_phi n).comp continuous_snd))⟩
  exact ⟨ContinuousMap.HomotopyWith.mk
    (ContinuousMap.Homotopy.mk K
      (by
        intro x
        dsimp [K]
        by_cases hx : delta ≤ rho n x
        · rw [if_pos hx]
          change collar n y y' q x = (if delta ≤ rho n x then collar n y y' q x else g (phi n x))
          rw [if_pos hx]
        · rw [if_neg hx]
          change H (0, phi n x) = (if delta ≤ rho n x then collar n y y' q x else g (phi n x))
          rw [if_neg hx]
          exact H.map_zero_left (phi n x))
      (by
        intro x
        dsimp [K]
        by_cases hx : delta ≤ rho n x
        · rw [if_pos hx]
          change collar n y y' q x = (if delta ≤ rho n x then collar n y y' q x else g' (phi n x))
          rw [if_pos hx]
        · rw [if_neg hx]
          change H (1, phi n x) = (if delta ≤ rho n x then collar n y y' q x else g' (phi n x))
          rw [if_neg hx]
          exact H.map_one_left (phi n x)))
    (by
      intro t x hx
      dsimp [K]
      have hge : delta ≤ rho n x := by
        have hr : rho n x = 1 := by
          rcases hx with ⟨i, hi | hi⟩
          · have hvec : vec n x i = -1 := by norm_num [vec, hi]
            have hle := norm_le_pi_norm (vec n x) i
            rw [hvec, norm_neg, norm_one] at hle
            exact le_antisymm (rho_le_one n x) hle
          · have hvec : vec n x i = 1 := by norm_num [vec, hi]
            have hle := norm_le_pi_norm (vec n x) i
            rw [hvec, norm_one] at hle
            exact le_antisymm (rho_le_one n x) hle
        linarith [delta_lt_one]
      rw [if_pos hge]
      change collar n y y' q x = (if delta ≤ rho n x then collar n y y' q x else g (phi n x))
      rw [if_pos hge])⟩



-- Radial compression: threshold deltaAt(s) grows from delta to 1.
def deltaAt (s : I) : ℝ := delta + (s : ℝ) * (1 - delta)

lemma deltaAt_pos (s : I) : 0 < deltaAt s := by
  unfold deltaAt
  have hs0 : (0 : ℝ) ≤ (s : ℝ) := s.property.1
  nlinarith [delta_pos, delta_lt_one]

lemma deltaAt_le_one (s : I) : deltaAt s ≤ 1 := by
  unfold deltaAt
  have hs1 : (s : ℝ) ≤ 1 := s.property.2
  nlinarith [delta_lt_one]

lemma deltaAt_zero : deltaAt 0 = delta := by simp [deltaAt]
lemma deltaAt_one : deltaAt 1 = 1 := by simp [deltaAt]

def coeffS (s : I) (x : I^(Fin n)) : ℝ := 1 / (2 * max (rho n x) (deltaAt s))

lemma coeffS_nonneg (s : I) (x : I^(Fin n)) : 0 ≤ coeffS n s x := by
  unfold coeffS
  exact div_nonneg zero_le_one (mul_nonneg (by norm_num)
    (le_max_of_le_right (deltaAt_pos s).le))

def phiSVal (s : I) (x : I^(Fin n)) (i : Fin n) : ℝ :=
  (1 / 2 : ℝ) + coeffS n s x * vec n x i

lemma phiSVal_mem (s : I) (x : I^(Fin n)) (i : Fin n) : phiSVal n s x i ∈ Set.Icc (0:ℝ) 1 := by
  have hcomp := norm_le_pi_norm (vec n x) i
  have hvecabs : |vec n x i| ≤ rho n x := by
    calc
      |vec n x i| = ‖vec n x i‖ := by rw [Real.norm_eq_abs]
      _ ≤ ‖vec n x‖ := hcomp
      _ = rho n x := rfl
  have hc0 := coeffS_nonneg n s x
  have hscaled : |coeffS n s x * vec n x i| ≤ (1 / 2 : ℝ) := by
    rw [abs_mul, abs_of_nonneg hc0]
    have hmul := mul_le_mul_of_nonneg_left hvecabs hc0
    have hden : 0 < 2 * max (rho n x) (deltaAt s) :=
      mul_pos (by norm_num) (lt_of_lt_of_le (deltaAt_pos s) (le_max_right _ _))
    have hcr : coeffS n s x * rho n x = rho n x / (2 * max (rho n x) (deltaAt s)) := by
      unfold coeffS; ring
    have hlehalf : rho n x / (2 * max (rho n x) (deltaAt s)) ≤ (1 / 2 : ℝ) := by
      rw [div_le_iff₀ hden]
      nlinarith [le_max_left (rho n x) (deltaAt s)]
    rw [hcr] at hmul
    exact hmul.trans hlehalf
  rcases abs_le.mp hscaled with ⟨hlo, hhi⟩
  constructor <;> dsimp [phiSVal] <;> nlinarith

def phiS (s : I) (x : I^(Fin n)) : I^(Fin n) :=
  fun i => ⟨phiSVal n s x i, phiSVal_mem n s x i⟩

lemma continuous_phiS : Continuous (fun p : I × I^(Fin n) => phiS n p.1 p.2) := by
  unfold phiS phiSVal coeffS
  apply continuous_pi
  intro i
  have hmax : Continuous (fun p : I × I^(Fin n) => max (rho n p.2) (deltaAt p.1)) := by
    exact (continuous_rho n).comp continuous_snd |>.max (continuous_const.add
      ((continuous_subtype_val.comp continuous_fst).mul continuous_const))
  have hden : Continuous (fun p : I × I^(Fin n) => 2 * max (rho n p.2) (deltaAt p.1)) := by
    exact continuous_const.mul hmax
  have hden_ne : ∀ p : I × I^(Fin n), 2 * max (rho n p.2) (deltaAt p.1) ≠ 0 := by
    intro p
    exact (mul_pos (by norm_num)
      (lt_of_lt_of_le (deltaAt_pos p.1) (le_max_right _ _))).ne'
  have hcoeff : Continuous (fun p : I × I^(Fin n) => 1 / (2 * max (rho n p.2) (deltaAt p.1))) :=
    continuous_const.div hden hden_ne
  have hveci : Continuous (fun p : I × I^(Fin n) => vec n p.2 i) := by
    dsimp [vec]; fun_prop
  exact (by
    exact continuous_const.add (hcoeff.mul hveci) : Continuous (fun p : I × I^(Fin n) =>
      (1 / 2 : ℝ) + 1 / (2 * max (rho n p.2) (deltaAt p.1)) * vec n p.2 i)).subtype_mk _

lemma phiS_boundary_of_rho_eq (s : I) {x : I^(Fin n)} (hx : rho n x = deltaAt s) :
    Cube.boundary (Fin n) (phiS n s x) := by
  have hvec : vec n (phiS n s x) = (1 / deltaAt s) • vec n x := by
    funext i
    simp [vec, phiS, phiSVal, coeffS, max_eq_right (le_of_eq hx)]
    field_simp [(deltaAt_pos s).ne']
    ring
  have hnorm : ‖vec n (phiS n s x)‖ = 1 := by
    rw [hvec, norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr (deltaAt_pos s))]
    rw [show ‖vec n x‖ = rho n x by rfl, hx]
    field_simp [(deltaAt_pos s).ne']
  rcases (IsGreatest.pi_norm (vec n (phiS n s x))).1 with ⟨i, hi⟩
  have habs : |vec n (phiS n s x) i| = 1 := by
    simpa [Real.norm_eq_abs, hnorm] using hi
  refine ⟨i, ?_⟩
  rcases eq_or_eq_neg_of_abs_eq habs with h | h
  · right
    apply Subtype.ext
    change (phiS n s x i : ℝ) = (1 : ℝ)
    change 2 * (phiS n s x i : ℝ) - 1 = 1 at h
    linarith
  · left
    apply Subtype.ext
    change (phiS n s x i : ℝ) = (0 : ℝ)
    change 2 * (phiS n s x i : ℝ) - 1 = -1 at h
    linarith

-- radial compression homotopy: collar at threshold deltaAt(s), core uses g ∘ phiS
def radialH (s : I) (x : I^(Fin n)) (g : C(I^(Fin n), Y)) (hg : ∀ z ∈ Cube.boundary (Fin n), g z = y) : Y :=
  if deltaAt s ≤ rho n x then y else g (phiS n s x)

lemma continuous_radialH (g : C(I^(Fin n), Y)) (hg : ∀ z ∈ Cube.boundary (Fin n), g z = y) :
    Continuous (fun p : I × I^(Fin n) => radialH n y p.1 p.2 g hg) := by
  unfold radialH
  refine Continuous.if ?_ ?_ ?_
  · intro p hp
    have hc : Continuous fun p : I × I^(Fin n) => rho n p.2 := (continuous_rho n).comp continuous_snd
    have hd : Continuous fun p : I × I^(Fin n) => deltaAt p.1 :=
      continuous_const.add ((continuous_subtype_val.comp continuous_fst).mul continuous_const)
    have hEq : rho n p.2 = deltaAt p.1 := (frontier_le_subset_eq hd hc hp).symm
    have hb : Cube.boundary (Fin n) (phiS n p.1 p.2) := phiS_boundary_of_rho_eq n p.1 hEq
    exact (hg _ hb).symm
  · exact continuous_const
  · exact g.continuous.comp (continuous_phiS n)

-- phiS 0 = phi and phiS 1 = id
lemma phiS_zero (x : I^(Fin n)) : phiS n 0 x = phi n x := by
  ext i
  change phiSVal n 0 x i = phiVal n x i
  simp [phiSVal, phiVal, coeffS, coeff, deltaAt]

lemma phiS_one (x : I^(Fin n)) : phiS n 1 x = x := by
  ext i
  change phiSVal n 1 x i = (x i : ℝ)
  have hmax : max (rho n x) (deltaAt 1) = 1 := by
    simp [deltaAt, max_eq_right (rho_le_one n x)]
  simp [phiSVal, coeffS, hmax, vec]
  ring_nf

-- collarMap at the constant path refl y is homotopic to g, rel boundary
lemma collarMap_refl_homotopic (g : GenLoop (Fin n) Y y) :
    GenLoop.Homotopic (collarMap n y y (Path.refl y) g) g := by
  have hg : ∀ z ∈ Cube.boundary (Fin n), g.1 z = y := g.2
  let H : C(I × I^(Fin n), Y) := ⟨fun p => radialH n y p.1 p.2 g.1 hg, continuous_radialH n y g.1 hg⟩
  refine ⟨ContinuousMap.HomotopyWith.mk (ContinuousMap.Homotopy.mk H ?_ ?_) ?_⟩
  · intro x
    dsimp [H, radialH]
    change (if deltaAt (0 : I) ≤ rho n x then y else g (phiS n 0 x)) =
      (if delta ≤ rho n x then collar n y y (Path.refl y) x else g (phi n x))
    rw [deltaAt_zero]
    change (if delta ≤ rho n x then y else g (phiS n 0 x)) =
      (if delta ≤ rho n x then collar n y y (Path.refl y) x else g (phi n x))
    by_cases hx : delta ≤ rho n x
    · rw [if_pos hx, if_pos hx]
      dsimp [collar]
      simp
    · rw [if_neg hx, if_neg hx]
      rw [phiS_zero]
  · intro x
    dsimp [H, radialH]
    change (if deltaAt (1 : I) ≤ rho n x then y else g (phiS n 1 x)) = g x
    by_cases hx : deltaAt 1 ≤ rho n x
    · -- deltaAt 1 = 1, so rho = 1, boundary => g x = y
      rw [if_pos hx]
      have hr : rho n x = 1 := le_antisymm (rho_le_one n x) (by simpa [deltaAt] using hx)
      have hb : Cube.boundary (Fin n) x := by
        have hnorm : ‖vec n x‖ = 1 := by simpa [rho] using hr
        rcases (IsGreatest.pi_norm (vec n x)).1 with ⟨i, hi⟩
        have habs : |vec n x i| = 1 := by simpa [Real.norm_eq_abs, hnorm] using hi
        refine ⟨i, ?_⟩
        rcases eq_or_eq_neg_of_abs_eq habs with h | h
        · right
          apply Subtype.ext
          change (x i : ℝ) = (1 : ℝ)
          change 2 * (x i : ℝ) - 1 = 1 at h
          linarith
        · left
          apply Subtype.ext
          change (x i : ℝ) = (0 : ℝ)
          change 2 * (x i : ℝ) - 1 = -1 at h
          linarith
      exact (g.2 x hb).symm
    · rw [if_neg hx]
      rw [phiS_one]
  · intro t x hx
    dsimp [H, radialH]
    have hge : deltaAt t ≤ rho n x := by
      have hr : rho n x = 1 := by
        rcases hx with ⟨i, hi | hi⟩
        · have hvec : vec n x i = -1 := by norm_num [vec, hi]
          have hle := norm_le_pi_norm (vec n x) i
          rw [hvec, norm_neg, norm_one] at hle
          exact le_antisymm (rho_le_one n x) hle
        · have hvec : vec n x i = 1 := by norm_num [vec, hi]
          have hle := norm_le_pi_norm (vec n x) i
          rw [hvec, norm_one] at hle
          exact le_antisymm (rho_le_one n x) hle
      rw [hr]
      exact deltaAt_le_one t
    change radialH n y t x g.1 hg = (collarMap n y y (Path.refl y) g) x
    dsimp [radialH]
    rw [if_pos hge]
    -- RHS: collarMap refl g x at boundary = y
    change y = (if delta ≤ rho n x then collar n y y (Path.refl y) x else g (phi n x))
    have hge' : delta ≤ rho n x := by
      have hr : rho n x = 1 := by
        rcases hx with ⟨i, hi | hi⟩
        · have hvec : vec n x i = -1 := by norm_num [vec, hi]
          have hle := norm_le_pi_norm (vec n x) i
          rw [hvec, norm_neg, norm_one] at hle
          exact le_antisymm (rho_le_one n x) hle
        · have hvec : vec n x i = 1 := by norm_num [vec, hi]
          have hle := norm_le_pi_norm (vec n x) i
          rw [hvec, norm_one] at hle
          exact le_antisymm (rho_le_one n x) hle
      linarith [delta_lt_one]
    rw [if_pos hge']
    dsimp [collar]
    simp



-- Helper: the radial collar parameter is a continuous map into I.
def radialParam (x : I^(Fin n)) : I :=
  ⟨min ((1 - rho n x) / (1 - delta)) 1, by
    constructor
    · exact le_min (div_nonneg (sub_nonneg.mpr (rho_le_one n x)) (by linarith [delta_lt_one])) zero_le_one
    · exact min_le_right _ _⟩

lemma continuous_radialParam : Continuous (radialParam n) := by
  unfold radialParam
  exact (((continuous_const.sub (continuous_rho n)).div_const (1-delta)).min continuous_const).subtype_mk _

lemma radialParam_one_of_delta {x : I^(Fin n)} (h : rho n x = delta) : radialParam n x = (1 : I) := by
  apply Subtype.ext
  dsimp [radialParam]
  rw [h]
  norm_num [delta]

lemma radialParam_zero_of_boundary {x : I^(Fin n)} (h : rho n x = 1) : radialParam n x = (0 : I) := by
  apply Subtype.ext
  dsimp [radialParam]
  rw [h]
  norm_num

-- rewrite collar in terms of radialParam
lemma collar_eq_radial (q : Path y' y) (x : I^(Fin n)) : collar n y y' q x = q (radialParam n x) := rfl

-- A homotopy of paths q ~ q' (rel endpoints) lifts to a rel-boundary homotopy of collarMap q g ~ collarMap q' g.
lemma collarMap_path_homotopic (q q' : Path y' y) (hqq : q.Homotopic q')
    (g : GenLoop (Fin n) Y y) :
    GenLoop.Homotopic (collarMap n y y' q g) (collarMap n y y' q' g) := by
  rcases hqq with ⟨H⟩
  let K : C(I × I^(Fin n), Y) :=
    ⟨fun p => if delta ≤ rho n p.2 then H (p.1, radialParam n p.2) else g (phi n p.2), by
      refine Continuous.if ?_ ?_ ?_
      · intro p hp
        have hc : Continuous fun p : I × I^(Fin n) => rho n p.2 := (continuous_rho n).comp continuous_snd
        have hr : rho n p.2 = delta := (frontier_le_subset_eq continuous_const hc hp).symm
        have hphiB : Cube.boundary (Fin n) (phi n p.2) := phi_boundary_of_rho_eq_delta n hr
        have hparam : radialParam n p.2 = (1 : I) := radialParam_one_of_delta n hr
        rw [hparam]
        have hend := H.prop p.1 (1 : I) (by simp)
        calc H (p.1, (1 : I)) = q (1 : I) := hend
          _ = y := q.target
          _ = g (phi n p.2) := (g.2 _ hphiB).symm
      · exact H.continuous.comp (continuous_fst.prodMk ((continuous_radialParam n).comp continuous_snd))
      · exact g.1.continuous.comp ((continuous_phi n).comp continuous_snd)⟩
  refine ⟨ContinuousMap.HomotopyWith.mk (ContinuousMap.Homotopy.mk K ?_ ?_) ?_⟩
  · intro x
    dsimp [K]
    change (if delta ≤ rho n x then H (0, radialParam n x) else g (phi n x)) =
      (if delta ≤ rho n x then collar n y y' q x else g (phi n x))
    by_cases hx : delta ≤ rho n x
    · rw [if_pos hx, if_pos hx]
      rw [collar_eq_radial]
      exact H.map_zero_left _
    · rw [if_neg hx, if_neg hx]
  · intro x
    dsimp [K]
    change (if delta ≤ rho n x then H (1, radialParam n x) else g (phi n x)) =
      (if delta ≤ rho n x then collar n y y' q' x else g (phi n x))
    by_cases hx : delta ≤ rho n x
    · rw [if_pos hx, if_pos hx]
      rw [collar_eq_radial]
      exact H.map_one_left _
    · rw [if_neg hx, if_neg hx]
  · intro t x hx
    dsimp [K]
    have hr : rho n x = 1 := by
      rcases hx with ⟨i, hi | hi⟩
      · have hvec : vec n x i = -1 := by norm_num [vec, hi]
        have hle := norm_le_pi_norm (vec n x) i
        rw [hvec, norm_neg, norm_one] at hle
        exact le_antisymm (rho_le_one n x) hle
      · have hvec : vec n x i = 1 := by norm_num [vec, hi]
        have hle := norm_le_pi_norm (vec n x) i
        rw [hvec, norm_one] at hle
        exact le_antisymm (rho_le_one n x) hle
    have hge : delta ≤ rho n x := by linarith [delta_lt_one]
    have hparam : radialParam n x = (0 : I) := radialParam_zero_of_boundary n hr
    rw [if_pos hge]
    change H (t, radialParam n x) = (if delta ≤ rho n x then collar n y y' q x else g (phi n x))
    rw [if_pos hge]
    rw [collar_eq_radial, hparam]
    exact H.prop t (0 : I) (by simp)



-- phiS fixes pointwise every cube-boundary point
lemma phiS_boundary_fixed {x : I^(Fin n)} (hx : Cube.boundary (Fin n) x) (s : I) :
    phiS n s x = x := by
  have hr : rho n x = 1 := by
    rcases hx with ⟨i, hi | hi⟩
    · have hvec : vec n x i = -1 := by norm_num [vec, hi]
      have hle := norm_le_pi_norm (vec n x) i
      rw [hvec, norm_neg, norm_one] at hle
      exact le_antisymm (rho_le_one n x) hle
    · have hvec : vec n x i = 1 := by norm_num [vec, hi]
      have hle := norm_le_pi_norm (vec n x) i
      rw [hvec, norm_one] at hle
      exact le_antisymm (rho_le_one n x) hle
  ext i
  change phiSVal n s x i = (x i : ℝ)
  have hmax : max (rho n x) (deltaAt s) = 1 := by rw [hr]; exact max_eq_left (deltaAt_le_one s)
  simp [phiSVal, coeffS, hmax, vec]
  ring

-- phi fixes every cube-boundary point
lemma phi_fixed_boundary {x : I^(Fin n)} (hx : Cube.boundary (Fin n) x) : phi n x = x := by
  rw [← phiS_zero n x]
  exact phiS_boundary_fixed n hx 0

-- phi sends boundary into boundary
lemma phi_boundary {x : I^(Fin n)} (hx : Cube.boundary (Fin n) x) : Cube.boundary (Fin n) (phi n x) := by
  rw [phi_fixed_boundary n hx]
  exact hx

-- any genloop f satisfies f ∘ phi ~ f rel boundary (reparametrization by phiS)
lemma genLoop_comp_phi_homotopic (f : GenLoop (Fin n) Y y) :
    GenLoop.Homotopic ⟨f.1.comp ⟨phi n, continuous_phi n⟩, by
      intro x hx; have hf : ∀ z ∈ Cube.boundary (Fin n), f z = y := f.2
      dsimp; rw [hf (phi n x) (phi_boundary n hx)]⟩ f := by
  have hf : ∀ z ∈ Cube.boundary (Fin n), f z = y := f.2
  let fphi : GenLoop (Fin n) Y y := ⟨f.1.comp ⟨phi n, continuous_phi n⟩, by
      intro x hx; dsimp; rw [hf (phi n x) (phi_boundary n hx)]⟩
  let K : C(I × I^(Fin n), Y) := ⟨fun p => f (phiS n p.1 p.2), by
    exact f.1.continuous.comp (continuous_phiS n)⟩
  refine ⟨ContinuousMap.HomotopyWith.mk (ContinuousMap.Homotopy.mk K ?_ ?_) ?_⟩
  · intro x
    dsimp [K, fphi]
    rw [phiS_zero]
  · intro x
    dsimp [K]
    rw [phiS_one]
  · intro t x hx
    dsimp [K, fphi]
    rw [phiS_boundary_fixed n hx t]
    rw [phi_fixed_boundary n hx]



lemma delta_sq_lt_delta : delta * delta < delta := by nlinarith [delta_pos, delta_lt_one]
lemma delta_sq_pos : 0 < delta * delta := mul_pos delta_pos delta_pos

-- rho(phi x) = rho x / delta for rho x <= delta
lemma rho_phi_of_le {x : I^(Fin n)} (hx : rho n x ≤ delta) : rho n (phi n x) = rho n x / delta := by
  by_cases hlt : rho n x < delta
  · have hvec : vec n (phi n x) = (1 / delta) • vec n x := by
      funext i
      simp [vec, phi, phiVal, coeff, max_eq_right (le_of_lt hlt)]
      field_simp [delta_pos.ne']
      ring
    rw [show rho n (phi n x) = ‖vec n (phi n x)‖ by rfl, hvec, norm_smul,
      Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr delta_pos)]
    change (1 / delta) * rho n x = rho n x / delta
    field_simp [delta_pos.ne']
  · have heq : rho n x = delta := le_antisymm hx (le_of_not_gt hlt)
    have hvec : vec n (phi n x) = (1 / delta) • vec n x := by
      funext i
      simp [vec, phi, phiVal, coeff, max_eq_right (le_of_eq heq)]
      field_simp [delta_pos.ne']
      ring
    rw [show rho n (phi n x) = ‖vec n (phi n x)‖ by rfl, hvec, norm_smul,
      Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr delta_pos)]
    have hnorm : ‖vec n x‖ = delta := by simpa [rho] using heq
    rw [hnorm]
    have : delta = rho n x := heq.symm
    rw [this]
    field_simp [delta_pos.ne']

lemma rho_phi_phi_of_le {x : I^(Fin n)} (hx : rho n x ≤ delta * delta) :
    rho n (phi n (phi n x)) = rho n x / (delta * delta) := by
  have hx1 : rho n x ≤ delta := by nlinarith [rho_nonneg n x, delta_sq_lt_delta, hx]
  have hxphi : rho n (phi n x) ≤ delta := by
    rw [rho_phi_of_le n hx1]
    rw [div_le_iff₀ delta_pos]
    nlinarith [hx]
  calc rho n (phi n (phi n x)) = rho n (phi n x) / delta := rho_phi_of_le n hxphi
    _ = (rho n x / delta) / delta := by rw [rho_phi_of_le n hx1]
    _ = rho n x / (delta * delta) := by ring

-- composite collarMap p (collarMap p.symm g) ~ g rel boundary
lemma collarMap_self_inverse (p : Path y y') (g : GenLoop (Fin n) Y y) :
    GenLoop.Homotopic (collarMap n y' y p (collarMap n y y' p.symm g)) g := by
  rcases Path.Homotopic.trans_symm p with ⟨Htr⟩
  let Hout : I → I → Y := fun s u => Htr (s, ⟨(u : ℝ) / 2, by
    constructor
    · exact div_nonneg u.property.1 (by norm_num)
    · nlinarith [u.property.2]⟩)
  let Hin : I → I → Y := fun s u => Htr (s, ⟨(1 : ℝ) / 2 + (u : ℝ) / 2, by
    constructor
    · nlinarith [u.property.1]
    · nlinarith [u.property.2]⟩)
  let K : C(I × I^(Fin n), Y) := ⟨fun sx =>
    if delta ≤ rho n sx.2 then Hout sx.1 (radialParam n sx.2)
    else if delta * delta ≤ rho n sx.2 then Hin sx.1 (radialParam n (phi n sx.2))
    else g (phi n (phi n sx.2)), by
      refine Continuous.if ?_ ?_ ?_
      · intro sx hsx
        have hc : Continuous fun sx : I × I^(Fin n) => rho n sx.2 := (continuous_rho n).comp continuous_snd
        have hr : rho n sx.2 = delta := (frontier_le_subset_eq continuous_const hc hsx).symm
        have hrphi : rho n (phi n sx.2) = 1 := by
          rw [rho_phi_of_le n (le_of_eq hr), hr]
          exact div_self delta_pos.ne'
        have hr' : rho n sx.2 = delta := hr
        have hp1 : radialParam n sx.2 = (1 : I) := radialParam_one_of_delta n hr
        have hp0 : radialParam n (phi n sx.2) = (0 : I) := by
          apply Subtype.ext; dsimp [radialParam]; rw [hrphi]; norm_num
        have hpos : delta * delta ≤ rho n sx.2 := by rw [hr]; exact le_of_lt delta_sq_lt_delta
        change Hout sx.1 (radialParam n sx.2) =
          (if delta * delta ≤ rho n sx.2 then Hin sx.1 (radialParam n (phi n sx.2)) else g (phi n (phi n sx.2)))
        rw [if_pos hpos]
        rw [hp1, hp0]
        unfold Hout Hin
        congr 2 <;> norm_num
      · unfold Hout
        apply Htr.continuous.comp
        apply continuous_fst.prodMk
        apply Continuous.subtype_mk
        exact (continuous_subtype_val.comp ((continuous_radialParam n).comp continuous_snd)).div_const 2
      · refine Continuous.if ?_ ?_ ?_
        · intro sx hsx
          have hc : Continuous fun sx : I × I^(Fin n) => rho n sx.2 := (continuous_rho n).comp continuous_snd
          have hr : rho n sx.2 = delta * delta := (frontier_le_subset_eq continuous_const hc hsx).symm
          have hrle : rho n sx.2 ≤ delta := by nlinarith [hr, delta_sq_lt_delta]
          have hrphi : rho n (phi n sx.2) = delta := by
            rw [rho_phi_of_le n hrle, hr]
            exact mul_div_cancel_right₀ delta delta_pos.ne'
          have hp1 : radialParam n (phi n sx.2) = (1 : I) := radialParam_one_of_delta n hrphi
          change Hin sx.1 (radialParam n (phi n sx.2)) = g (phi n (phi n sx.2))
          rw [hp1]
          have hend := Htr.prop sx.1 (1 : I) (by simp)
          have hrr : rho n (phi n (phi n sx.2)) = 1 := by
            rw [rho_phi_phi_of_le n (by simpa [pow_two] using le_of_eq hr), hr]
            exact div_self (mul_ne_zero delta_pos.ne' delta_pos.ne')
          have hb : Cube.boundary (Fin n) (phi n (phi n sx.2)) := by
            have hnorm : ‖vec n (phi n (phi n sx.2))‖ = 1 := by simpa [rho] using hrr
            rcases (IsGreatest.pi_norm (vec n (phi n (phi n sx.2)))).1 with ⟨i, hi⟩
            have habs : |vec n (phi n (phi n sx.2)) i| = 1 := by simpa [Real.norm_eq_abs, hnorm] using hi
            refine ⟨i, ?_⟩
            rcases eq_or_eq_neg_of_abs_eq habs with h | h
            · right; apply Subtype.ext; change (phi n (phi n sx.2) i : ℝ) = 1
              change 2 * (phi n (phi n sx.2) i : ℝ) - 1 = 1 at h; linarith
            · left; apply Subtype.ext; change (phi n (phi n sx.2) i : ℝ) = 0
              change 2 * (phi n (phi n sx.2) i : ℝ) - 1 = -1 at h; linarith
          calc Hin sx.1 (1 : I) = Htr (sx.1, (1 : I)) := by unfold Hin; congr 2 <;> norm_num
            _ = (p.trans p.symm) (1 : I) := hend
            _ = y := (p.trans p.symm).target
            _ = g (phi n (phi n sx.2)) := (g.2 _ hb).symm
        · unfold Hin
          apply Htr.continuous.comp
          apply continuous_fst.prodMk
          apply Continuous.subtype_mk
          exact continuous_const.add ((continuous_subtype_val.comp ((continuous_radialParam n).comp ((continuous_phi n).comp continuous_snd))).div_const 2)
        · exact g.1.continuous.comp (((continuous_phi n).comp (continuous_phi n)).comp continuous_snd)⟩
  let f0 : GenLoop (Fin n) Y y := collarMap n y' y p (collarMap n y y' p.symm g)
  let f1 : GenLoop (Fin n) Y y := collarMap n y y (Path.refl y) (collarMap n y y (Path.refl y) g)
  have hout_zero (u : I) : Hout (0 : I) u = p u := by
    dsimp [Hout]
    let u2 : I := ⟨(u : ℝ) / 2, by
      constructor
      · exact div_nonneg u.property.1 (by norm_num)
      · nlinarith [u.property.2]⟩
    refine (Htr.map_zero_left u2).trans ?_
    change (p.trans p.symm) u2 = p u
    rw [Path.trans_apply]
    rw [dif_pos]
    · congr 1
      apply Subtype.ext
      dsimp [u2]
      ring
    · dsimp [u2]
      have hu_le : (u : ℝ) ≤ 1 := u.property.2
      nlinarith
  have hin_zero (u : I) : Hin (0 : I) u = p.symm u := by
    dsimp [Hin]
    let u2 : I := ⟨(1 : ℝ) / 2 + (u : ℝ) / 2, by
      constructor
      · nlinarith [u.property.1]
      · nlinarith [u.property.2]⟩
    refine (Htr.map_zero_left u2).trans ?_
    change (p.trans p.symm) u2 = p.symm u
    rw [Path.trans_apply]
    by_cases hu0 : (u : ℝ) = 0
    · rw [dif_pos]
      · dsimp [u2]
        have huI : u = 0 := Subtype.ext hu0
        subst u
        simp
      · dsimp [u2]
        nlinarith [hu0]
    · rw [dif_neg]
      · congr 1
        apply Subtype.ext
        dsimp [u2]
        ring
      · dsimp [u2]
        have hupos : 0 < (u : ℝ) := lt_of_le_of_ne u.property.1 (Ne.symm hu0)
        nlinarith
  have hout_at_zero (t : I) : Hout t (0 : I) = y := by
    dsimp [Hout]
    have hz : (⟨((0 : ℝ) / 2), by norm_num⟩ : I) = (0 : I) := by
      apply Subtype.ext
      norm_num
    exact (congrArg (fun z : I => Htr (t, z)) hz).trans (Htr.source t)
  have hout_one (u : I) : Hout (1 : I) u = y := by
    dsimp [Hout]
    let u2 : I := ⟨(u : ℝ) / 2, by
      constructor
      · exact div_nonneg u.property.1 (by norm_num)
      · nlinarith [u.property.2]⟩
    refine (Htr.map_one_left u2).trans ?_
    simp
  have hin_one (u : I) : Hin (1 : I) u = y := by
    dsimp [Hin]
    let u2 : I := ⟨(1 : ℝ) / 2 + (u : ℝ) / 2, by
      constructor
      · nlinarith [u.property.1]
      · nlinarith [u.property.2]⟩
    refine (Htr.map_one_left u2).trans ?_
    simp
  have hK : GenLoop.Homotopic f0 f1 := by
    refine ⟨ContinuousMap.HomotopyWith.mk (ContinuousMap.Homotopy.mk K ?_ ?_) ?_⟩
    · intro x
      dsimp [K, f0]
      by_cases h1 : delta ≤ rho n x
      · rw [if_pos h1]
        rw [hout_zero]
        change p (radialParam n x) =
          (if delta ≤ rho n x then collar n y' y p x else (collarMap n y y' p.symm g) (phi n x))
        rw [if_pos h1]
        exact (collar_eq_radial n y' y p x).symm
      · by_cases h2 : delta * delta ≤ rho n x
        · rw [if_neg h1, if_pos h2]
          have hxle : rho n x ≤ delta := le_of_lt (lt_of_not_ge h1)
          have hrphi : delta ≤ rho n (phi n x) := by
            rw [rho_phi_of_le n hxle, le_div_iff₀ delta_pos]
            nlinarith [h2]
          rw [hin_zero]
          change p.symm (radialParam n (phi n x)) =
            (if delta ≤ rho n x then collar n y' y p x else (collarMap n y y' p.symm g) (phi n x))
          rw [if_neg h1]
          change p.symm (radialParam n (phi n x)) =
            (if delta ≤ rho n (phi n x) then collar n y y' p.symm (phi n x)
             else g (phi n (phi n x)))
          rw [if_pos hrphi]
          exact (collar_eq_radial n y y' p.symm (phi n x)).symm
        · rw [if_neg h1, if_neg h2]
          have hxle : rho n x ≤ delta := le_of_lt (lt_of_not_ge h1)
          have hrphi_lt : rho n (phi n x) < delta := by
            rw [rho_phi_of_le n hxle, div_lt_iff₀ delta_pos]
            nlinarith [h2]
          change g (phi n (phi n x)) =
            (if delta ≤ rho n x then collar n y' y p x else (collarMap n y y' p.symm g) (phi n x))
          rw [if_neg h1]
          change g (phi n (phi n x)) =
            (if delta ≤ rho n (phi n x) then collar n y y' p.symm (phi n x)
             else g (phi n (phi n x)))
          rw [if_neg (not_le.mpr hrphi_lt)]
    · intro x
      dsimp [K, f1]
      by_cases h1 : delta ≤ rho n x
      · rw [if_pos h1]
        rw [hout_one]
        change y =
          (if delta ≤ rho n x then collar n y y (Path.refl y) x
           else (collarMap n y y (Path.refl y) g) (phi n x))
        rw [if_pos h1]
        dsimp [collar]
        simp
      · by_cases h2 : delta * delta ≤ rho n x
        · rw [if_neg h1, if_pos h2]
          rw [hin_one]
          change y = (collarMap n y y (Path.refl y) (collarMap n y y (Path.refl y) g)) x
          change y =
            (if delta ≤ rho n x then collar n y y (Path.refl y) x
             else (collarMap n y y (Path.refl y) g) (phi n x))
          rw [if_neg h1]
          change y =
            (if delta ≤ rho n (phi n x) then collar n y y (Path.refl y) (phi n x)
             else g (phi n (phi n x)))
          rw [if_pos]
          · dsimp [collar]
            simp
          · have hxle : rho n x ≤ delta := le_of_lt (lt_of_not_ge h1)
            rw [rho_phi_of_le n hxle, le_div_iff₀ delta_pos]
            nlinarith [h2]
        · rw [if_neg h1, if_neg h2]
          have hxle : rho n x ≤ delta := le_of_lt (lt_of_not_ge h1)
          have hrphi_lt : rho n (phi n x) < delta := by
            rw [rho_phi_of_le n hxle, div_lt_iff₀ delta_pos]
            nlinarith [h2]
          change g (phi n (phi n x)) =
            (collarMap n y y (Path.refl y) (collarMap n y y (Path.refl y) g)) x
          change g (phi n (phi n x)) =
            (if delta ≤ rho n x then collar n y y (Path.refl y) x
             else (collarMap n y y (Path.refl y) g) (phi n x))
          rw [if_neg h1]
          change g (phi n (phi n x)) =
            (if delta ≤ rho n (phi n x) then collar n y y (Path.refl y) (phi n x)
             else g (phi n (phi n x)))
          rw [if_neg (not_le.mpr hrphi_lt)]
    · intro t x hx
      dsimp [K, f0]
      have hr : rho n x = 1 := by
        rcases hx with ⟨i, hi | hi⟩
        · have hvec : vec n x i = -1 := by norm_num [vec, hi]
          have hle := norm_le_pi_norm (vec n x) i
          rw [hvec, norm_neg, norm_one] at hle
          exact le_antisymm (rho_le_one n x) hle
        · have hvec : vec n x i = 1 := by norm_num [vec, hi]
          have hle := norm_le_pi_norm (vec n x) i
          rw [hvec, norm_one] at hle
          exact le_antisymm (rho_le_one n x) hle
      have hge : delta ≤ rho n x := by linarith [delta_lt_one]
      rw [if_pos hge]
      have hrp : radialParam n x = (0 : I) := radialParam_zero_of_boundary n hr
      rw [hrp]
      rw [hout_at_zero]
      change y = (if delta ≤ rho n x then collar n y' y p x else (collarMap n y y' p.symm g) (phi n x))
      rw [if_pos hge]
      exact (collar_eq_zero_of_boundary n y' y p hx).symm
  exact hK.trans ((collarMap_refl_homotopic n y (collarMap n y y (Path.refl y) g)).trans
    (collarMap_refl_homotopic n y g))


end
end CollarImpl

open CollarImpl

/-- Full collar-pair construction: the higher basepoint-change equivalence data
is proved outright.  `F`/`G` push a based generalized loop into the cube interior
and run the path (or its reverse) on a thin collar; `collarMap_self_inverse` gives
the homotopy inverses via the `p.trans p.symm` contraction, and preservation plus
the homotopy inverse gives reflection. -/
theorem solution (Y : Type v) [TopologicalSpace Y]
    (y y' : Y) (p : Path y y') (k : ℕ) :
    ∃ F : GenLoop (Fin (k+2)) Y y → GenLoop (Fin (k+2)) Y y',
      ∃ G : GenLoop (Fin (k+2)) Y y' → GenLoop (Fin (k+2)) Y y,
        (∀ g g', GenLoop.Homotopic g g' ↔ GenLoop.Homotopic (F g) (F g')) ∧
        (∀ g g', GenLoop.Homotopic g g' ↔ GenLoop.Homotopic (G g) (G g')) ∧
        (∀ g, Nonempty (GenLoop.Homotopic (G (F g)) g)) ∧
        (∀ g', Nonempty (GenLoop.Homotopic (F (G g')) g')) := by
  let F : GenLoop (Fin (k+2)) Y y → GenLoop (Fin (k+2)) Y y' :=
    fun g => CollarImpl.collarMap (k+2) y y' p.symm g
  let G : GenLoop (Fin (k+2)) Y y' → GenLoop (Fin (k+2)) Y y :=
    fun g => CollarImpl.collarMap (k+2) y' y p g
  refine ⟨F, G, ?_, ?_, ?_, ?_⟩
  · intro g g'
    constructor
    · intro h
      exact CollarImpl.collarMap_preserves_homotopic (k+2) y y' p.symm g g' h
    · intro h
      have hGg : GenLoop.Homotopic (G (F g)) g := CollarImpl.collarMap_self_inverse (k+2) y y' p g
      have hGg' : GenLoop.Homotopic (G (F g')) g' := CollarImpl.collarMap_self_inverse (k+2) y y' p g'
      have hm : GenLoop.Homotopic (G (F g)) (G (F g')) :=
        CollarImpl.collarMap_preserves_homotopic (k+2) y' y p (F g) (F g') h
      exact hGg.symm.trans (hm.trans hGg')
  · intro g g'
    constructor
    · intro h
      exact CollarImpl.collarMap_preserves_homotopic (k+2) y' y p g g' h
    · intro h
      have hFg : GenLoop.Homotopic (F (G g)) g := by
        simpa [F, G] using (CollarImpl.collarMap_self_inverse (k+2) y' y p.symm g)
      have hFg' : GenLoop.Homotopic (F (G g')) g' := by
        simpa [F, G] using (CollarImpl.collarMap_self_inverse (k+2) y' y p.symm g')
      have hm : GenLoop.Homotopic (F (G g)) (F (G g')) :=
        CollarImpl.collarMap_preserves_homotopic (k+2) y y' p.symm (G g) (G g') h
      exact hFg.symm.trans (hm.trans hFg')
  · intro g
    exact ⟨CollarImpl.collarMap_self_inverse (k+2) y y' p g⟩
  · intro g'
    refine ⟨?_⟩
    simpa [F, G] using (CollarImpl.collarMap_self_inverse (k+2) y' y p.symm g')
