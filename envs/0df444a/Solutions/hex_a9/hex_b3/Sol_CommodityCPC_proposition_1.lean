-- Prove2me | solution 1 for CommodityCPC.proposition_1
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T05:20:48.707202+00:00
-- url     : https://prove2.me/submissions/879343e2-e77c-4360-9fdc-b528be0ccbab

import Mathlib
import Definitions.hex_bd.hex_1e.Def_CommodityCPC_Model

open MeasureTheory ProbabilityTheory CommodityCPC

noncomputable section
namespace CPCAux

abbrev Ω := CommodityCPC.Params.Ω

instance P_prob : IsProbabilityMeasure (P : Measure Ω) := by
  unfold P; infer_instance

def lin (v : Fin 4 → ℝ) (ω : Ω) : ℝ := ∑ k, v k * ω k
def dot (v u : Fin 4 → ℝ) : ℝ := ∑ k, v k * u k

lemma coord_mp (k : Fin 4) : MeasurePreserving (fun ω : Ω => ω k) P (gaussianReal 0 1) :=
  measurePreserving_eval (fun _ => gaussianReal 0 1) k

lemma coord_indep : iIndepFun (fun k (ω : Ω) => ω k) P :=
  iIndepFun_pi (μ := fun _ : Fin 4 => gaussianReal 0 1) (X := fun _ => id)
    (fun _ => aemeasurable_id)

lemma coord_memLp (k : Fin 4) : MemLp (fun ω : Ω => ω k) 2 P :=
  (memLp_id_gaussianReal (μ := 0) (v := 1) 2).comp_measurePreserving (coord_mp k)

lemma coord_int (k : Fin 4) : ∫ ω, ω k ∂P = 0 := by
  have h : ∫ x, x ∂(P.map fun ω : Ω => ω k) = ∫ ω, ω k ∂P :=
    integral_map (measurable_pi_apply k).aemeasurable aestronglyMeasurable_id
  rw [(coord_mp k).map_eq, integral_id_gaussianReal] at h
  exact h.symm

lemma coord_sq (k : Fin 4) : ∫ ω, ω k * ω k ∂P = 1 := by
  have hv := variance_fun_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_integral measurable_id'.aemeasurable] at hv
  simp only [integral_id_gaussianReal, sub_zero] at hv
  have h : ∫ x, x ^ 2 ∂(P.map fun ω : Ω => ω k) = ∫ ω, (ω k) ^ 2 ∂P :=
    integral_map (measurable_pi_apply k).aemeasurable (by fun_prop)
  rw [(coord_mp k).map_eq] at h
  simp_rw [← sq]; rw [← h]; exact_mod_cast hv

lemma coord_mul (k l : Fin 4) : ∫ ω, ω k * ω l ∂P = if k = l then 1 else 0 := by
  split_ifs with h
  · subst h; exact coord_sq k
  · rw [(coord_indep.indepFun h).integral_fun_mul_eq_mul_integral
      (coord_memLp k).aestronglyMeasurable (coord_memLp l).aestronglyMeasurable]
    simp [coord_int]

lemma lin_memLp (v : Fin 4 → ℝ) : MemLp (lin v) 2 P := by
  unfold lin
  exact memLp_finsetSum _ (fun k _ => (coord_memLp k).const_mul (v k))

lemma lin_int (v : Fin 4 → ℝ) : ∫ ω, lin v ω ∂P = 0 := by
  unfold lin
  rw [integral_finsetSum _ (fun k _ => ((coord_memLp k).integrable one_le_two).const_mul (v k))]
  simp [integral_const_mul, coord_int]

lemma lin_mul_int (v u : Fin 4 → ℝ) : ∫ ω, lin v ω * lin u ω ∂P = dot v u := by
  have : ∀ ω, lin v ω * lin u ω = ∑ k, ∑ l, (v k * u l) * (ω k * ω l) := by
    intro ω; unfold lin; rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  simp_rw [this]
  have hi : ∀ k l, Integrable (fun ω : Ω => (v k * u l) * (ω k * ω l)) P := fun k l =>
    ((coord_memLp k).integrable_mul (coord_memLp l)).const_mul _
  rw [integral_finsetSum _ (fun k _ => integrable_finsetSum _ (fun l _ => hi k l))]
  simp_rw [integral_finsetSum _ (fun l _ => hi _ l), integral_const_mul, coord_mul]
  simp [dot]

lemma hZ : HasGaussianLaw (fun ω : Ω => ω) P := by
  have := iIndepFun.hasGaussianLaw (P := P) (X := fun k (ω : Ω) => ω k)
    (fun k => ⟨by rw [(coord_mp k).map_eq]; infer_instance⟩) coord_indep
  exact this

def Lc (v : Fin 4 → ℝ) : (Fin 4 → ℝ) →L[ℝ] ℝ := ∑ k, v k • ContinuousLinearMap.proj k

lemma Lc_apply (v : Fin 4 → ℝ) (ω : Ω) : Lc v ω = lin v ω := by
  simp [Lc, lin]

lemma pair_gauss (v u : Fin 4 → ℝ) : HasGaussianLaw (fun ω => (lin v ω, lin u ω)) P := by
  have := hZ.map_fun ((Lc v).prod (Lc u))
  simpa [Lc_apply] using this

lemma cov_lin (v u : Fin 4 → ℝ) : cov[lin v, lin u; P] = dot v u := by
  unfold covariance
  simp [lin_int, lin_mul_int]

lemma orth {v u : Fin 4 → ℝ} (h : dot v u = 0) {g : ℝ → ℝ} (hg : Measurable g) :
    ∫ ω, lin v ω * g (lin u ω) ∂P = 0 := by
  have hind : IndepFun (lin v) (lin u) P :=
    (pair_gauss v u).indepFun_of_covariance_eq_zero (by rw [cov_lin]; exact h)
  have h2 : IndepFun (lin v) (fun ω => g (lin u ω)) P := hind.comp measurable_id hg
  rw [h2.integral_fun_mul_eq_mul_integral (lin_memLp v).aestronglyMeasurable
    (hg.comp_aemeasurable (lin_memLp u).aestronglyMeasurable.aemeasurable).aestronglyMeasurable]
  simp [lin_int]


lemma im {f g : Ω → ℝ} (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    Integrable (fun ω => f ω * g ω) P := hf.integrable_mul hg

lemma quad {R Y q h : Ω → ℝ} (hR : MemLp R 2 P) (hY : MemLp Y 2 P) (hq : MemLp q 2 P)
    (hh : MemLp h 2 P) (t : ℝ) :
    ∫ ω, (R ω - (q ω + t * h ω) - Y ω) * (q ω + t * h ω) ∂P =
      ∫ ω, (R ω - q ω - Y ω) * q ω ∂P + t * ∫ ω, (R ω - 2 * q ω - Y ω) * h ω ∂P
        - t ^ 2 * ∫ ω, h ω * h ω ∂P := by
  have e : ∀ ω, (R ω - (q ω + t * h ω) - Y ω) * (q ω + t * h ω) =
      ((R ω - q ω - Y ω) * q ω + t * ((R ω - 2 * q ω - Y ω) * h ω)) - t ^ 2 * (h ω * h ω) := by
    intro ω; ring
  simp_rw [e]
  have h1 : Integrable (fun ω => (R ω - q ω - Y ω) * q ω) P := im ((hR.sub hq).sub hY) hq
  have h2 : Integrable (fun ω => (R ω - 2 * q ω - Y ω) * h ω) P :=
    im ((hR.sub (hq.const_mul 2)).sub hY) hh
  have h3 : Integrable (fun ω => h ω * h ω) P := im hh hh
  have h12 : Integrable (fun ω => (R ω - q ω - Y ω) * q ω + t * ((R ω - 2 * q ω - Y ω) * h ω)) P :=
    h1.add (h2.const_mul t)
  rw [integral_sub h12 (h3.const_mul _), integral_add h1 (h2.const_mul t),
    integral_const_mul, integral_const_mul]

variable (p : Params)

def ea : Fin 4 → ℝ := ![p.σa, 0, 0, 0]
def es (θ : ℝ) : Fin 4 → ℝ := ![θ * p.σa * p.ρ, θ * p.σa * Real.sqrt (1 - p.ρ ^ 2), 0, 0]
def sv : Firm → Fin 4 → ℝ
  | .A => ![p.σa, 0, p.σA, 0]
  | .B => ![p.σa, 0, p.σB * p.η, p.σB * Real.sqrt (1 - p.η ^ 2)]

lemma εa_eq : p.εa = lin (ea p) := by
  funext ω; simp [Params.εa, lin, ea, Fin.sum_univ_four]

lemma εs_eq (θ : ℝ) : p.εs θ = lin (es p θ) := by
  funext ω; simp [Params.εs, Params.σs, lin, es, Fin.sum_univ_four]; ring

lemma signal_eq (i : Firm) : p.signal i = lin (sv p i) := by
  funext ω; cases i <;> simp [Params.signal, Params.εa, Params.εf, lin, sv, Fin.sum_univ_four] <;> ring

def cbar (k : Subgame) (i : Firm) : ℝ :=
  match k i with
  | .C => p.μs
  | .F => p.w

def cc (k : Subgame) (i : Firm) : ℝ :=
  match k i with
  | .C => 1
  | .F => 0

lemma cost_eq (θ : ℝ) (k : Subgame) (i : Firm) (ω : Ω) :
    p.cost θ k i ω = cbar p k i + cc k i * p.εs θ ω := by
  unfold Params.cost cbar cc; cases k i <;> simp [Params.s]

def R (θ : ℝ) (k : Subgame) (i : Firm) (ω : Ω) : ℝ := p.a + p.εa ω - p.cost θ k i ω

lemma R_eq (θ : ℝ) (k : Subgame) (i : Firm) (ω : Ω) :
    R p θ k i ω = (p.a - cbar p k i) + lin (fun l => ea p l - cc k i * es p θ l) ω := by
  simp only [R, cost_eq, εa_eq, εs_eq, lin, Fin.sum_univ_four]; ring

lemma R_memLp (θ : ℝ) (k : Subgame) (i : Firm) : MemLp (R p θ k i) 2 P := by
  have : R p θ k i = fun ω => (p.a - cbar p k i) + lin (fun l => ea p l - cc k i * es p θ l) ω := by
    funext ω; exact R_eq p θ k i ω
  rw [this]
  have h := (memLp_const (μ := (P : Measure Ω)) (p := 2) (p.a - cbar p k i)).add
    (lin_memLp (fun l => ea p l - cc k i * es p θ l))
  exact h

lemma signal_memLp (i : Firm) : MemLp (p.signal i) 2 P := by
  rw [signal_eq]; exact lin_memLp _

lemma signal_meas (i : Firm) : Measurable (p.signal i) := by
  rw [signal_eq]; unfold lin
  first
  | exact Finset.measurable_sum _ fun k _ => (measurable_pi_apply k).const_mul _
  | exact Finset.measurable_fun_sum _ fun k _ => (measurable_pi_apply k).const_mul _

lemma other_ne (i : Firm) : i.other ≠ i := by cases i <;> simp [Firm.other]

lemma realized (θ : ℝ) (k : Subgame) (i : Firm) (σ : Firm → ℝ → ℝ) (ω : Ω) :
    (p.game θ k).realizedPayoff i σ ω =
      (R p θ k i ω - σ i (p.signal i ω) - p.γ * σ i.other (p.signal i.other ω)) *
        σ i (p.signal i ω) := by
  simp only [BayesianGame.realizedPayoff, Params.game, Params.profit, Params.price, R]; ring

lemma payoff_eq (θ : ℝ) (k : Subgame) (i : Firm) (σ : Firm → ℝ → ℝ) :
    (p.game θ k).exAntePayoff i σ = ∫ ω,
      (R p θ k i ω - σ i (p.signal i ω) - p.γ * σ i.other (p.signal i.other ω)) *
        σ i (p.signal i ω) ∂P := by
  simp only [BayesianGame.exAntePayoff, realized]; rfl

lemma payoff_update (θ : ℝ) (k : Subgame) (i : Firm) (σ : Firm → ℝ → ℝ) (g : ℝ → ℝ) :
    (p.game θ k).exAntePayoff i (Function.update σ i g) = ∫ ω,
      (R p θ k i ω - g (p.signal i ω) - p.γ * σ i.other (p.signal i.other ω)) *
        g (p.signal i ω) ∂P := by
  rw [payoff_eq]; simp [Function.update_of_ne (other_ne i)]

lemma adm_iff (θ : ℝ) (k : Subgame) (i : Firm) (g : ℝ → ℝ) :
    (p.game θ k).Admissible i g ↔ Measurable g ∧ MemLp (fun ω => g (p.signal i ω)) 2 P :=
  Iff.rfl

def FOC (θ : ℝ) (k : Subgame) (σ : Firm → ℝ → ℝ) (i : Firm) : Prop :=
  ∀ g : ℝ → ℝ, Measurable g → MemLp (fun ω => g (p.signal i ω)) 2 P →
    ∫ ω, (R p θ k i ω - 2 * σ i (p.signal i ω) - p.γ * σ i.other (p.signal i.other ω)) *
      g (p.signal i ω) ∂P = 0

lemma bne_of_foc (θ : ℝ) (k : Subgame) (σ : Firm → ℝ → ℝ)
    (hadm : ∀ i, (p.game θ k).Admissible i (σ i)) (hfoc : ∀ i, FOC p θ k σ i) :
    (p.game θ k).IsBNE σ := by
  refine ⟨hadm, fun i g hg => ?_⟩
  rw [payoff_update, payoff_eq]
  have hq : MemLp (fun ω => σ i (p.signal i ω)) 2 P := (hadm i).2
  have hY : MemLp (fun ω => p.γ * σ i.other (p.signal i.other ω)) 2 P :=
    (hadm i.other).2.const_mul _
  have hh : MemLp (fun ω => g (p.signal i ω) - σ i (p.signal i ω)) 2 P := hg.2.sub hq
  have hQ := quad (R_memLp p θ k i) hY hq hh 1
  have hf := hfoc i (fun x => g x - σ i x) (hg.1.sub (hadm i).1) hh
  simp only [one_mul, add_sub_cancel, one_pow] at hQ
  rw [hQ, hf]
  have : 0 ≤ ∫ ω, (g (p.signal i ω) - σ i (p.signal i ω)) *
      (g (p.signal i ω) - σ i (p.signal i ω)) ∂P :=
    integral_nonneg fun ω => mul_self_nonneg _
  nlinarith

lemma foc_of_bne (θ : ℝ) (k : Subgame) (σ : Firm → ℝ → ℝ) (hσ : (p.game θ k).IsBNE σ)
    (i : Firm) : FOC p θ k σ i := by
  intro g hg hgL
  have hq : MemLp (fun ω => σ i (p.signal i ω)) 2 P := (hσ.1 i).2
  have hY : MemLp (fun ω => p.γ * σ i.other (p.signal i.other ω)) 2 P :=
    (hσ.1 i.other).2.const_mul _
  set L := ∫ ω, (R p θ k i ω - 2 * σ i (p.signal i ω) - p.γ * σ i.other (p.signal i.other ω)) *
      g (p.signal i ω) ∂P
  set H := ∫ ω, g (p.signal i ω) * g (p.signal i ω) ∂P
  have hH : 0 ≤ H := integral_nonneg fun ω => mul_self_nonneg _
  have key : ∀ t : ℝ, t * L - t ^ 2 * H ≤ 0 := by
    intro t
    have hadm : (p.game θ k).Admissible i (fun x => σ i x + t * g x) :=
      ⟨(hσ.1 i).1.add (hg.const_mul t), hq.add (hgL.const_mul t)⟩
    have h1 := hσ.2 i _ hadm
    rw [payoff_update, payoff_eq] at h1
    rw [quad (R_memLp p θ k i) hY hq hgL t] at h1
    linarith
  have := key (L / (H + 1))
  have hpos : 0 < H + 1 := by linarith
  rw [div_pow] at this
  have e : L / (H + 1) * L - L ^ 2 / (H + 1) ^ 2 * H = L ^ 2 / (H + 1) ^ 2 := by
    field_simp; ring
  rw [e] at this
  have : L ^ 2 ≤ 0 := by
    have := div_nonpos_iff.mp this
    rcases this with ⟨_, h⟩ | ⟨h, _⟩
    · nlinarith [sq_nonneg L, pow_pos hpos 2]
    · exact h
  nlinarith [sq_nonneg L]


lemma int_quad {u v : Ω → ℝ} (hu : MemLp u 2 P) (hv : MemLp v 2 P) (a b c : ℝ) :
    ∫ ω, (a * (u ω * u ω) + b * (u ω * v ω) + c * (v ω * v ω)) ∂P =
      a * ∫ ω, u ω * u ω ∂P + b * ∫ ω, u ω * v ω ∂P + c * ∫ ω, v ω * v ω ∂P := by
  have i1 : Integrable (fun ω => a * (u ω * u ω)) P := (im hu hu).const_mul a
  have i2 : Integrable (fun ω => b * (u ω * v ω)) P := (im hu hv).const_mul b
  have i3 : Integrable (fun ω => c * (v ω * v ω)) P := (im hv hv).const_mul c
  have i12 : Integrable (fun ω => a * (u ω * u ω) + b * (u ω * v ω)) P := i1.add i2
  rw [integral_add i12 i3, integral_add i1 i2,
    integral_const_mul, integral_const_mul, integral_const_mul]

lemma abstract_unique {u v : Ω → ℝ} (hu : MemLp u 2 P) (hv : MemLp v 2 P) {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (h1 : ∫ ω, (2 * u ω + γ * v ω) * u ω ∂P = 0)
    (h2 : ∫ ω, (2 * v ω + γ * u ω) * v ω ∂P = 0) :
    u =ᵐ[P] 0 := by
  have e1 : ∫ ω, (2 * u ω + γ * v ω) * u ω ∂P =
      ∫ ω, (2 * (u ω * u ω) + γ * (u ω * v ω) + 0 * (v ω * v ω)) ∂P := by
    congr 1; funext ω; ring
  have e2 : ∫ ω, (2 * v ω + γ * u ω) * v ω ∂P =
      ∫ ω, (0 * (u ω * u ω) + γ * (u ω * v ω) + 2 * (v ω * v ω)) ∂P := by
    congr 1; funext ω; ring
  rw [e1, int_quad hu hv] at h1
  rw [e2, int_quad hu hv] at h2
  have n1 : 0 ≤ ∫ ω, (1 * (u ω * u ω) + 2 * (u ω * v ω) + 1 * (v ω * v ω)) ∂P :=
    integral_nonneg fun ω => by show (0:ℝ) ≤ _; nlinarith [sq_nonneg (u ω + v ω)]
  have n2 : 0 ≤ ∫ ω, (1 * (u ω * u ω) + (-2) * (u ω * v ω) + 1 * (v ω * v ω)) ∂P :=
    integral_nonneg fun ω => by show (0:ℝ) ≤ _; nlinarith [sq_nonneg (u ω - v ω)]
  rw [int_quad hu hv] at n1 n2
  have hX : 0 ≤ ∫ ω, u ω * u ω ∂P := integral_nonneg fun ω => mul_self_nonneg _
  have hY : 0 ≤ ∫ ω, v ω * v ω ∂P := integral_nonneg fun ω => mul_self_nonneg _
  have hX0 : ∫ ω, u ω * u ω ∂P = 0 := by nlinarith
  have := (integral_eq_zero_iff_of_nonneg (fun ω => mul_self_nonneg (u ω)) (im hu hu)).1 hX0
  filter_upwards [this] with ω hω
  simpa using hω

lemma unique (θ : ℝ) (k : Subgame) (σ τ : Firm → ℝ → ℝ) (hσ : (p.game θ k).IsBNE σ)
    (hτ : ∀ i, (p.game θ k).Admissible i (τ i)) (hfoc : ∀ i, FOC p θ k τ i) (i : Firm) :
    (fun ω => σ i (p.signal i ω)) =ᵐ[P] fun ω => τ i (p.signal i ω) := by
  have hd : ∀ j, MemLp (fun ω => σ j (p.signal j ω) - τ j (p.signal j ω)) 2 P :=
    fun j => (hσ.1 j).2.sub (hτ j).2
  have key : ∀ j, ∫ ω, (2 * (σ j (p.signal j ω) - τ j (p.signal j ω)) +
      p.γ * (σ j.other (p.signal j.other ω) - τ j.other (p.signal j.other ω))) *
      (σ j (p.signal j ω) - τ j (p.signal j ω)) ∂P = 0 := by
    intro j
    have hm : Measurable fun x => σ j x - τ j x := (hσ.1 j).1.sub (hτ j).1
    have h1 := foc_of_bne p θ k σ hσ j _ hm (hd j)
    have h2 := hfoc j _ hm (hd j)
    have hA : Integrable (fun ω => (R p θ k j ω - 2 * σ j (p.signal j ω) -
        p.γ * σ j.other (p.signal j.other ω)) * (σ j (p.signal j ω) - τ j (p.signal j ω))) P :=
      im (((R_memLp p θ k j).sub ((hσ.1 j).2.const_mul 2)).sub ((hσ.1 j.other).2.const_mul _))
        (hd j)
    have hB : Integrable (fun ω => (R p θ k j ω - 2 * τ j (p.signal j ω) -
        p.γ * τ j.other (p.signal j.other ω)) * (σ j (p.signal j ω) - τ j (p.signal j ω))) P :=
      im (((R_memLp p θ k j).sub ((hτ j).2.const_mul 2)).sub ((hτ j.other).2.const_mul _))
        (hd j)
    have := integral_sub hA hB
    rw [h1, h2, sub_zero] at this
    rw [← neg_eq_zero, ← integral_neg, ← this]
    congr 1; funext ω; ring
  have hoo : ∀ j : Firm, j.other.other = j := by intro j; cases j <;> rfl
  have hu := abstract_unique (hd i) (hd i.other) p.hγ0 p.hγ1 (key i)
    (by have := key i.other; rw [hoo] at this; exact this)
  filter_upwards [hu] with ω hω
  simpa [sub_eq_zero] using hω

/-- FOC for an affine profile. -/
lemma foc_linear (θ : ℝ) (k : Subgame) (α b : Firm → ℝ) (i : Firm)
    (h1 : p.a - cbar p k i - 2 * α i - p.γ * α i.other = 0)
    (h2 : dot (fun l => ea p l - cc k i * es p θ l - 2 * b i * sv p i l -
      p.γ * b i.other * sv p i.other l) (sv p i) = 0) :
    FOC p θ k (fun j x => α j + b j * x) i := by
  intro g hg _
  have e : ∀ ω, (R p θ k i ω - 2 * (α i + b i * p.signal i ω) -
      p.γ * (α i.other + b i.other * p.signal i.other ω)) * g (p.signal i ω) =
      lin (fun l => ea p l - cc k i * es p θ l - 2 * b i * sv p i l -
        p.γ * b i.other * sv p i.other l) ω * g (lin (sv p i) ω) := by
    intro ω
    rw [R_eq, signal_eq p i, signal_eq p i.other]
    congr 1
    simp only [lin, Fin.sum_univ_four]
    linear_combination h1
  simp_rw [e]
  exact orth h2 hg

lemma linear_adm (θ : ℝ) (k : Subgame) (α b : Firm → ℝ) (i : Firm) :
    (p.game θ k).Admissible i ((fun j x => α j + b j * x) i) := by
  refine ⟨by fun_prop, ?_⟩
  have h := (memLp_const (μ := (P : Measure Ω)) (p := 2) (α i)).add
    ((signal_memLp p i).const_mul (b i))
  exact h

lemma profit_eq (θ : ℝ) (k : Subgame) (σ τ : Firm → ℝ → ℝ) (hσ : (p.game θ k).IsBNE σ)
    (hτ : ∀ i, (p.game θ k).Admissible i (τ i)) (hfoc : ∀ i, FOC p θ k τ i) (i : Firm) :
    p.exAnteProfit θ k i σ = ∫ ω, τ i (p.signal i ω) * τ i (p.signal i ω) ∂P := by
  unfold Params.exAnteProfit
  rw [payoff_eq]
  have u1 := unique p θ k σ τ hσ hτ hfoc i
  have u2 := unique p θ k σ τ hσ hτ hfoc i.other
  have : ∫ ω, (R p θ k i ω - σ i (p.signal i ω) - p.γ * σ i.other (p.signal i.other ω)) *
      σ i (p.signal i ω) ∂P = ∫ ω, (R p θ k i ω - τ i (p.signal i ω) -
        p.γ * τ i.other (p.signal i.other ω)) * τ i (p.signal i ω) ∂P := by
    apply integral_congr_ae
    filter_upwards [u1, u2] with ω h1 h2
    rw [h1, h2]
  rw [this]
  have hf := hfoc i (τ i) (hτ i).1 (hτ i).2
  have hA : Integrable (fun ω => (R p θ k i ω - 2 * τ i (p.signal i ω) -
      p.γ * τ i.other (p.signal i.other ω)) * τ i (p.signal i ω)) P :=
    im (((R_memLp p θ k i).sub ((hτ i).2.const_mul 2)).sub ((hτ i.other).2.const_mul _)) (hτ i).2
  have hB : Integrable (fun ω => τ i (p.signal i ω) * τ i (p.signal i ω)) P := im (hτ i).2 (hτ i).2
  have := integral_add hA hB
  rw [hf, zero_add] at this
  rw [← this]
  congr 1; funext ω; ring

lemma linear_sq (α b : ℝ) (i : Firm) :
    ∫ ω, (α + b * p.signal i ω) * (α + b * p.signal i ω) ∂P =
      α ^ 2 + b ^ 2 * dot (sv p i) (sv p i) := by
  have e : ∀ ω, (α + b * p.signal i ω) * (α + b * p.signal i ω) =
      α ^ 2 + (2 * α * b * lin (sv p i) ω + b ^ 2 * (lin (sv p i) ω * lin (sv p i) ω)) := by
    intro ω; rw [signal_eq]; ring
  simp_rw [e]
  have h1 := (lin_memLp (sv p i)).integrable one_le_two
  have h2 := im (lin_memLp (sv p i)) (lin_memLp (sv p i))
  have i1 : Integrable (fun ω => 2 * α * b * lin (sv p i) ω) P := h1.const_mul _
  have i2 : Integrable (fun ω => b ^ 2 * (lin (sv p i) ω * lin (sv p i) ω)) P := h2.const_mul _
  have i12 : Integrable (fun ω => 2 * α * b * lin (sv p i) ω +
    b ^ 2 * (lin (sv p i) ω * lin (sv p i) ω)) P := i1.add i2
  rw [integral_add (integrable_const _) i12,
    integral_add i1 i2, integral_const_mul, integral_const_mul,
    lin_int, lin_mul_int]
  simp


lemma sqrt_sq_η : Real.sqrt (1 - p.η ^ 2) * Real.sqrt (1 - p.η ^ 2) = 1 - p.η ^ 2 :=
  Real.mul_self_sqrt (by nlinarith [p.hη0, p.hη1])

lemma dot_ss (i : Firm) : dot (sv p i) (sv p i) = p.σa ^ 2 + p.σf i ^ 2 := by
  have h : Real.sqrt (1 - p.η ^ 2) ^ 2 = 1 - p.η ^ 2 := Real.sq_sqrt (by nlinarith [p.hη0, p.hη1])
  cases i <;> simp [dot, sv, Fin.sum_univ_four, Params.σf] <;> ring_nf <;> simp only [h] <;> ring

lemma dot_resid (θ c B B' : ℝ) (i : Firm) :
    dot (fun l => ea p l - c * es p θ l - 2 * B * sv p i l - p.γ * B' * sv p i.other l) (sv p i) =
      p.σa ^ 2 - c * p.ρ * θ * p.σa ^ 2 - 2 * B * (p.σa ^ 2 + p.σf i ^ 2) -
        p.γ * B' * (p.σa ^ 2 + p.η * p.σA * p.σB) := by
  have h : Real.sqrt (1 - p.η ^ 2) ^ 2 = 1 - p.η ^ 2 := Real.sq_sqrt (by nlinarith [p.hη0, p.hη1])
  cases i <;> simp [dot, sv, ea, es, Fin.sum_univ_four, Params.σf, Firm.other] <;> ring_nf <;>
    simp only [h] <;> ring

lemma lam_D (i : Firm) : p.lam i * (p.σa ^ 2 + p.σf i ^ 2) = p.σa ^ 2 := by
  have : 0 < p.σa ^ 2 + p.σf i ^ 2 := by have := p.hσa; positivity
  unfold Params.lam; field_simp

lemma beta_eq : (1 + p.β) * p.σa ^ 2 = p.σa ^ 2 + p.η * p.σA * p.σB := by
  have := p.hσa
  unfold Params.β; field_simp

lemma lam_pos (i : Firm) : 0 < p.lam i := by
  have := p.hσa
  unfold Params.lam; positivity

lemma den_pos : 0 < 4 - p.γ ^ 2 * p.lam .A * p.lam .B * (1 + p.β) ^ 2 := by
  have ha := p.hσa; have hA := p.hσA; have hB := p.hσB
  have hη0 := p.hη0; have hη1 := p.hη1; have hγ0 := p.hγ0; have hγ1 := p.hγ1
  have hDA : 0 < p.σa ^ 2 + p.σA ^ 2 := by positivity
  have hDB : 0 < p.σa ^ 2 + p.σB ^ 2 := by positivity
  have e : p.lam .A * p.lam .B * (1 + p.β) ^ 2 =
      (p.σa ^ 2 + p.η * p.σA * p.σB) ^ 2 / ((p.σa ^ 2 + p.σA ^ 2) * (p.σa ^ 2 + p.σB ^ 2)) := by
    unfold Params.lam Params.β Params.σf; field_simp
  have hle : p.lam .A * p.lam .B * (1 + p.β) ^ 2 ≤ 1 := by
    rw [e, div_le_one (by positivity)]
    have h1 : 0 ≤ p.η * p.σA * p.σB := by positivity
    have h2 : p.η * p.σA * p.σB ≤ p.σA * p.σB := by
      have : 0 < p.σA * p.σB := by positivity
      nlinarith
    have h3 : 2 * p.σA * p.σB ≤ p.σA ^ 2 + p.σB ^ 2 := by nlinarith [sq_nonneg (p.σA - p.σB)]
    have h4 : (p.σa ^ 2 + p.η * p.σA * p.σB) ^ 2 ≤ (p.σa ^ 2 + p.σA * p.σB) ^ 2 := by
      have : 0 ≤ p.σa ^ 2 + p.η * p.σA * p.σB := by positivity
      nlinarith
    nlinarith [sq_nonneg (p.σA * p.σB), sq_nonneg p.σa]
  have hg : p.γ ^ 2 ≤ 1 := by nlinarith
  have h0 : 0 ≤ p.lam .A * p.lam .B * (1 + p.β) ^ 2 := by
    have := lam_pos p .A; have := lam_pos p .B; positivity
  nlinarith

lemma kappa_mul : p.κ * (4 - p.γ ^ 2 * p.lam .A * p.lam .B * (1 + p.β) ^ 2) = 1 := by
  have := den_pos p
  unfold Params.κ; field_simp

lemma kappa_pos : 0 < p.κ := by
  have := den_pos p; unfold Params.κ; positivity

theorem main (θ : ℝ) (k : Subgame) (α b : Firm → ℝ)
    (h1 : ∀ i, p.a - cbar p k i - 2 * α i - p.γ * α i.other = 0)
    (h2 : ∀ i, p.lam i - cc k i * p.ρ * θ * p.lam i - 2 * b i -
      p.γ * b i.other * (1 + p.β) * p.lam i = 0) :
    (p.game θ k).IsBNE (fun j x => α j + b j * x) ∧
    (∀ σ, (p.game θ k).IsBNE σ → ∀ i,
      (fun ω => σ i (p.signal i ω)) =ᵐ[P] fun ω => α i + b i * p.signal i ω) ∧
    (∀ σ, (p.game θ k).IsBNE σ → ∀ i,
      p.exAnteProfit θ k i σ = α i ^ 2 + b i ^ 2 * (p.σa ^ 2 + p.σf i ^ 2)) := by
  have hfoc : ∀ i, FOC p θ k (fun j x => α j + b j * x) i := by
    intro i
    apply foc_linear p θ k α b i (h1 i)
    rw [dot_resid]
    have hl := lam_D p i
    have hb := beta_eq p
    linear_combination (p.σa ^ 2 + p.σf i ^ 2) * h2 i
      + (cc k i * p.ρ * θ - 1 + p.γ * b i.other * (1 + p.β)) * hl + p.γ * b i.other * hb
  have hadm := linear_adm p θ k α b
  refine ⟨bne_of_foc p θ k _ hadm hfoc, fun σ hσ i => unique p θ k σ _ hσ hadm hfoc i,
    fun σ hσ i => ?_⟩
  rw [profit_eq p θ k σ _ hσ hadm hfoc i, linear_sq, dot_ss]


lemma beta_nonneg : 0 ≤ p.β := by
  have := p.hσa; have := p.hσA; have := p.hσB; have := p.hη0
  unfold Params.β; positivity

lemma four_sub_pos : 0 < 4 - p.γ ^ 2 := by nlinarith [p.hγ0, p.hγ1]

def ff_main (θ : ℝ) := main p θ FF (fun _ => (p.a - p.w) / (2 + p.γ))
    (fun i => (2 - p.γ * p.lam i.other * (1 + p.β)) * p.κ * p.lam i)
    (by
      have := p.hγ0
      intro i; cases i <;> simp only [cbar, FF] <;> field_simp <;> ring)
    (by
      have hk := kappa_mul p
      intro i; cases i <;> simp only [cc, FF, Firm.other]
      · linear_combination (-p.lam .A) * hk
      · linear_combination (-p.lam .B) * hk)

def cc_main (θ : ℝ) := main p θ CC (fun _ => (p.a - p.μs) / (2 + p.γ))
    (fun i => (1 - p.ρ * θ) * (2 - p.γ * p.lam i.other * (1 + p.β)) * p.κ * p.lam i)
    (by
      have := p.hγ0
      intro i; cases i <;> simp only [cbar, CC] <;> field_simp <;> ring)
    (by
      have hk := kappa_mul p
      intro i; cases i <;> simp only [cc, CC, Firm.other]
      · linear_combination (-(1 - p.ρ * θ) * p.lam .A) * hk
      · linear_combination (-(1 - p.ρ * θ) * p.lam .B) * hk)

def fcα : Firm → ℝ
  | .A => ((2 - p.γ) * p.a - 2 * p.w + p.γ * p.μs) / (4 - p.γ ^ 2)
  | .B => ((2 - p.γ) * p.a - 2 * p.μs + p.γ * p.w) / (4 - p.γ ^ 2)

def fcb (θ : ℝ) : Firm → ℝ
  | .A => (2 - (1 - p.ρ * θ) * p.γ * p.lam .B * (1 + p.β)) * p.κ * p.lam .A
  | .B => (2 * (1 - p.ρ * θ) - p.γ * p.lam .A * (1 + p.β)) * p.κ * p.lam .B

def cfα : Firm → ℝ
  | .A => ((2 - p.γ) * p.a - 2 * p.μs + p.γ * p.w) / (4 - p.γ ^ 2)
  | .B => ((2 - p.γ) * p.a - 2 * p.w + p.γ * p.μs) / (4 - p.γ ^ 2)

def cfb (θ : ℝ) : Firm → ℝ
  | .A => (2 * (1 - p.ρ * θ) - p.γ * p.lam .B * (1 + p.β)) * p.κ * p.lam .A
  | .B => (2 - (1 - p.ρ * θ) * p.γ * p.lam .A * (1 + p.β)) * p.κ * p.lam .B

def fc_main (θ : ℝ) := main p θ FC (fcα p) (fcb p θ)
    (by
      have := four_sub_pos p
      intro i; cases i <;> simp only [cbar, FC, fcα, Firm.other] <;> field_simp <;> ring)
    (by
      have hk := kappa_mul p
      intro i; cases i <;> simp only [cc, FC, Firm.other, fcb]
      · linear_combination (-p.lam .A) * hk
      · linear_combination (-(1 - p.ρ * θ) * p.lam .B) * hk)

def cf_main (θ : ℝ) := main p θ CF (cfα p) (cfb p θ)
    (by
      have := four_sub_pos p
      intro i; cases i <;> simp only [cbar, CF, cfα, Firm.other] <;> field_simp <;> ring)
    (by
      have hk := kappa_mul p
      intro i; cases i <;> simp only [cc, CF, Firm.other, cfb]
      · linear_combination (-(1 - p.ρ * θ) * p.lam .A) * hk
      · linear_combination (-p.lam .B) * hk)


lemma D_pos (i : Firm) : 0 < p.σa ^ 2 + p.σf i ^ 2 := by have := p.hσa; positivity

lemma condexp_lin (v : Fin 4 → ℝ) (i : Firm) :
    (fun ω => (dot v (sv p i) / dot (sv p i) (sv p i)) * p.signal i ω) =ᵐ[P]
      P[lin v | p.signalAlgebra i] := by
  have hm : p.signalAlgebra i ≤ (inferInstance : MeasurableSpace Ω) := (signal_meas p i).comap_le
  set c := dot v (sv p i) / dot (sv p i) (sv p i) with hc
  have hD : dot (sv p i) (sv p i) ≠ 0 := by rw [dot_ss]; exact (D_pos p i).ne'
  refine ae_eq_condExp_of_forall_setIntegral_eq hm ((lin_memLp v).integrable one_le_two)
    (fun s _ _ => (((signal_memLp p i).integrable one_le_two).const_mul c).integrableOn) ?_ ?_
  · rintro s ⟨B, hB, rfl⟩ _
    have hsm : MeasurableSet (p.signal i ⁻¹' B) := signal_meas p i hB
    rw [← integral_indicator hsm, ← integral_indicator hsm]
    set g : ℝ → ℝ := B.indicator (fun _ => (1 : ℝ)) with hgdef
    have hg : Measurable g := measurable_const.indicator hB
    set w : Fin 4 → ℝ := fun l => v l - c * sv p i l with hw
    have hdw : dot w (sv p i) = 0 := by
      have : dot w (sv p i) = dot v (sv p i) - c * dot (sv p i) (sv p i) := by
        simp only [hw, dot, Fin.sum_univ_four]; ring
      rw [this, hc]; field_simp; ring
    have e1 : ∀ ω, (p.signal i ⁻¹' B).indicator (fun ω => c * p.signal i ω) ω =
        c * (lin (sv p i) ω * g (lin (sv p i) ω)) := by
      intro ω; rw [← signal_eq]
      by_cases h : p.signal i ω ∈ B <;> simp [Set.indicator, h, hgdef]
    have e2 : ∀ ω, (p.signal i ⁻¹' B).indicator (lin v) ω =
        lin w ω * g (lin (sv p i) ω) + c * (lin (sv p i) ω * g (lin (sv p i) ω)) := by
      intro ω
      have hl : lin v ω = lin w ω + c * lin (sv p i) ω := by
        simp only [hw, lin, Fin.sum_univ_four]; ring
      have hs : lin (sv p i) ω = p.signal i ω := by rw [signal_eq]
      rw [hs]
      by_cases h : p.signal i ω ∈ B <;> simp [Set.indicator, h, hgdef, hl, hs]
    simp_rw [e1, e2]
    have hgL : MemLp (fun ω => g (lin (sv p i) ω)) 2 P := by
      refine MemLp.of_bound (hg.comp (by unfold lin; fun_prop)).aestronglyMeasurable 1 ?_
      filter_upwards with ω
      by_cases h : lin (sv p i) ω ∈ B <;> simp [hgdef, Set.indicator, h]
    have i1 := im (lin_memLp w) hgL
    have i2 := im (lin_memLp (sv p i)) hgL
    rw [integral_add i1 (i2.const_mul c), orth hdw hg, zero_add]
  · have : Measurable[p.signalAlgebra i] (p.signal i) := comap_measurable _
    exact (this.const_mul c).aestronglyMeasurable

end CPCAux
end


open CommodityCPC MeasureTheory

lemma cpc_sq_up {x y M C : ℝ} (h0 : 0 ≤ x) (hxy : x < y) (hM : 0 < M) :
    C + x ^ 2 * M < C + y ^ 2 * M := by
  have : x ^ 2 < y ^ 2 := by nlinarith
  have := mul_lt_mul_of_pos_right this hM
  linarith

theorem solution (p : Params) (hρ : 0 < p.ρ) :
    (∀ θ : ℝ, 0 < θ → (∃ σ, (p.game θ CC).IsBNE σ) ∧ ∃ σ, (p.game θ FC).IsBNE σ) ∧
    (∀ (i : Firm) (θ1 θ2 : ℝ) (σ1 σ2 : Firm → ℝ → ℝ), 0 < θ1 → θ1 < θ2 →
      (p.game θ1 CC).IsBNE σ1 → (p.game θ2 CC).IsBNE σ2 →
      (1 / p.ρ ≤ θ1 →
        p.exAnteProfit θ1 CC i σ1 ≤ p.exAnteProfit θ2 CC i σ2 ∧
        (p.γ * p.lam i.other * (1 + p.β) ≠ 2 →
          p.exAnteProfit θ1 CC i σ1 < p.exAnteProfit θ2 CC i σ2)) ∧
      (θ2 ≤ 1 / p.ρ →
        p.exAnteProfit θ2 CC i σ2 ≤ p.exAnteProfit θ1 CC i σ1 ∧
        (p.γ * p.lam i.other * (1 + p.β) ≠ 2 →
          p.exAnteProfit θ2 CC i σ2 < p.exAnteProfit θ1 CC i σ1))) ∧
    (p.γ ≠ 0 → ∀ (θ1 θ2 : ℝ) (σ1 σ2 : Firm → ℝ → ℝ), 0 < θ1 → θ1 < θ2 →
      (p.game θ1 FC).IsBNE σ1 → (p.game θ2 FC).IsBNE σ2 →
      (p.θTA ≤ θ1 → p.exAnteProfit θ1 FC .A σ1 < p.exAnteProfit θ2 FC .A σ2) ∧
      (θ2 ≤ p.θTA → p.exAnteProfit θ2 FC .A σ2 < p.exAnteProfit θ1 FC .A σ1) ∧
      (p.θTB ≤ θ1 → p.exAnteProfit θ1 FC .B σ1 < p.exAnteProfit θ2 FC .B σ2) ∧
      (θ2 ≤ p.θTB → p.exAnteProfit θ2 FC .B σ2 < p.exAnteProfit θ1 FC .B σ1)) := by
  have hκ := CPCAux.kappa_pos p
  have hβ := CPCAux.beta_nonneg p
  refine ⟨fun θ _ => ⟨⟨_, (CPCAux.cc_main p θ).1⟩, ⟨_, (CPCAux.fc_main p θ).1⟩⟩, ?_, ?_⟩
  · intro i θ1 θ2 σ1 σ2 hθ1 h12 hb1 hb2
    set m := (2 - p.γ * p.lam i.other * (1 + p.β)) * p.κ * p.lam i with hm
    set D := p.σa ^ 2 + p.σf i ^ 2
    have hD : 0 < D := CPCAux.D_pos p i
    have hP : ∀ θ σ, (p.game θ CC).IsBNE σ → p.exAnteProfit θ CC i σ =
        ((p.a - p.μs) / (2 + p.γ)) ^ 2 + (1 - p.ρ * θ) ^ 2 * (m ^ 2 * D) := by
      intro θ σ hσ; rw [(CPCAux.cc_main p θ).2.2 σ hσ i]; ring
    rw [hP θ1 σ1 hb1, hP θ2 σ2 hb2]
    have hM : 0 ≤ m ^ 2 * D := by positivity
    have hMpos : p.γ * p.lam i.other * (1 + p.β) ≠ 2 → 0 < m ^ 2 * D := by
      intro h
      have : m ≠ 0 := by
        rw [hm]
        have := CPCAux.lam_pos p i
        refine mul_ne_zero (mul_ne_zero ?_ hκ.ne') this.ne'
        intro h'; exact h (by linarith)
      positivity
    have hρθ : p.ρ * θ1 < p.ρ * θ2 := mul_lt_mul_of_pos_left h12 hρ
    constructor
    · intro h
      have h1 : 1 ≤ p.ρ * θ1 := by
        rw [div_le_iff₀ hρ] at h; linarith
      have hsq : (1 - p.ρ * θ1) ^ 2 < (1 - p.ρ * θ2) ^ 2 := by nlinarith
      refine ⟨by nlinarith, fun h' => ?_⟩
      have := hMpos h'
      nlinarith
    · intro h
      have h1 : p.ρ * θ2 ≤ 1 := by
        rw [le_div_iff₀ hρ] at h; linarith
      have hsq : (1 - p.ρ * θ2) ^ 2 < (1 - p.ρ * θ1) ^ 2 := by nlinarith
      refine ⟨by nlinarith, fun h' => ?_⟩
      have := hMpos h'
      nlinarith
  · intro hγ θ1 θ2 σ1 σ2 hθ1 h12 hb1 hb2
    have hγp : 0 < p.γ := lt_of_le_of_ne p.hγ0 (Ne.symm hγ)
    have hlA := CPCAux.lam_pos p .A
    have hlB := CPCAux.lam_pos p .B
    set cB := p.γ * p.lam .B * (1 + p.β) with hcB
    set cA := p.γ * p.lam .A * (1 + p.β) with hcA
    have hcBp : 0 < cB := by positivity
    have hDA : 0 < p.σa ^ 2 + p.σf .A ^ 2 := CPCAux.D_pos p .A
    have hDB : 0 < p.σa ^ 2 + p.σf .B ^ 2 := CPCAux.D_pos p .B
    have hMA : 0 < (p.κ * p.lam .A) ^ 2 * (p.σa ^ 2 + p.σf .A ^ 2) := by positivity
    have hMB : 0 < (p.κ * p.lam .B) ^ 2 * (p.σa ^ 2 + p.σf .B ^ 2) := by positivity
    have hPA : ∀ θ σ, (p.game θ FC).IsBNE σ → p.exAnteProfit θ FC .A σ =
        CPCAux.fcα p .A ^ 2 + (2 - cB + p.ρ * cB * θ) ^ 2 *
          ((p.κ * p.lam .A) ^ 2 * (p.σa ^ 2 + p.σf .A ^ 2)) := by
      intro θ σ hσ; rw [(CPCAux.fc_main p θ).2.2 σ hσ .A]; simp only [CPCAux.fcb]; ring
    have hPB : ∀ θ σ, (p.game θ FC).IsBNE σ → p.exAnteProfit θ FC .B σ =
        CPCAux.fcα p .B ^ 2 + (2 - cA - 2 * p.ρ * θ) ^ 2 *
          ((p.κ * p.lam .B) ^ 2 * (p.σa ^ 2 + p.σf .B ^ 2)) := by
      intro θ σ hσ; rw [(CPCAux.fc_main p θ).2.2 σ hσ .B]; simp only [CPCAux.fcb]; ring
    have hTA : p.θTA = (-2 + cB) / (p.ρ * cB) := by
      simp only [Params.θTA, hcB]; ring
    have hTB : p.θTB = (2 - cA) / (2 * p.ρ) := by
      simp only [Params.θTB, hcA]
    have hρc : 0 < p.ρ * cB := by positivity
    have hstepA : p.ρ * cB * θ1 < p.ρ * cB * θ2 := mul_lt_mul_of_pos_left h12 hρc
    have hstepB : 2 * p.ρ * θ1 < 2 * p.ρ * θ2 := mul_lt_mul_of_pos_left h12 (by positivity)
    rw [hPA θ1 σ1 hb1, hPA θ2 σ2 hb2, hPB θ1 σ1 hb1, hPB θ2 σ2 hb2]
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
    · rw [hTA, div_le_iff₀ hρc] at h
      have e : θ1 * (p.ρ * cB) = p.ρ * cB * θ1 := by ring
      exact cpc_sq_up (by linarith) (by linarith) hMA
    · rw [hTA, le_div_iff₀ hρc] at h
      have e : θ2 * (p.ρ * cB) = p.ρ * cB * θ2 := by ring
      have := cpc_sq_up (C := CPCAux.fcα p .A ^ 2) (x := -(2 - cB + p.ρ * cB * θ2))
        (y := -(2 - cB + p.ρ * cB * θ1)) (by linarith) (by linarith) hMA
      simpa only [neg_sq] using this
    · rw [hTB, div_le_iff₀ (by positivity)] at h
      have e : θ1 * (2 * p.ρ) = 2 * p.ρ * θ1 := by ring
      have := cpc_sq_up (C := CPCAux.fcα p .B ^ 2) (x := -(2 - cA - 2 * p.ρ * θ1))
        (y := -(2 - cA - 2 * p.ρ * θ2)) (by linarith) (by linarith) hMB
      simpa only [neg_sq] using this
    · rw [hTB, le_div_iff₀ (by positivity)] at h
      have e : θ2 * (2 * p.ρ) = 2 * p.ρ * θ2 := by ring
      exact cpc_sq_up (by linarith) (by linarith) hMB
