-- Prove2me | solution 1 for LeblSCV.BallPolydisc.riemann_extension
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T01:54:40.180488+00:00
-- url     : https://prove2.me/submissions/d07a538e-77dd-40e3-a40c-71f3dff2d81c

import Mathlib
import Definitions.hex_27.hex_71.Def_LeblSCV_BallPolydisc_IsLocallyBoundedIn
import Theorems.hex_67.hex_b6.Thm_LeblSCV_Germs_germRing_ufd
import Theorems.hex_49.hex_bf.Thm_LeblSCV_Holomorphic_identity_theorem
open Set Filter Topology Metric
private lemma hol_of_diff {n : ℕ} {U : Set (Fin n → ℂ)} (ho : IsOpen U) {h : (Fin n → ℂ) → ℂ} (hd : DifferentiableOn ℂ h U) : LeblSCV.Holomorphic.IsHolomorphicOn h U := by
  classical
  constructor
  · intro p hp; have ct := (hd.differentiableAt (ho.mem_nhds hp)).continuousAt.norm
    let N := {z | ‖h z‖ < ‖h p‖ + 1}; refine ⟨N,ct (Iio_mem_nhds (by linarith)),‖h p‖+1,fun z hz => hz.1.le⟩
  · intro z hz k
    have d : Differentiable ℂ (fun ξ : ℂ => Function.update z k (z k + ξ)) := by
      apply differentiable_pi.mpr; intro j; by_cases eq : j=k <;> simp [Function.update,eq] <;> fun_prop
    apply DifferentiableAt.comp (x := (0:ℂ)) _ (d _); simpa using hd.differentiableAt (ho.mem_nhds hz)

open Filter Topology Set LeblSCV.Germs LeblSCV.BallPolydisc Asymptotics
private lemma clear_powers {R : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R] (a b : R) (hb : b ≠ 0) (h : ∀ m : ℕ, ∃ v, a^m*b = b^m*v) : b ∣ a := by
  obtain ⟨s,t,c,hst,rfl,rfl⟩ := UniqueFactorizationMonoid.exists_reduced_factors' a b hb
  have hc : c ≠ 0 := left_ne_zero_of_mul hb
  have hd (m : ℕ) : t^m ∣ c*t := by
    obtain ⟨v,e⟩ := h m
    have eq : t^m*v = s^m*(c*t) := mul_left_cancel₀ (pow_ne_zero m hc) (by simpa only [mul_pow,mul_assoc] using e.symm)
    have rel : IsRelPrime (t^m) (s^m) := hst.symm.pow_left.pow_right
    exact rel.dvd_of_dvd_mul_left ⟨v,eq.symm⟩
  have unit : IsUnit t := by by_contra nu; obtain ⟨m,hm⟩ := FiniteMultiplicity.of_not_isUnit nu hb; exact hm (hd (m+1))
  exact mul_dvd_mul_left c unit.dvd

private lemma damped_diff {n : ℕ} {U : Set (Fin n → ℂ)} (ho : IsOpen U) {g f : (Fin n → ℂ) → ℂ} (hg : DifferentiableOn ℂ g U) (hf : DifferentiableOn ℂ f (U \ g ⁻¹' {0})) (hb : IsLocallyBoundedIn f U (g ⁻¹' {0})) (m : ℕ) : DifferentiableOn ℂ (fun z => f z^m*g z^2) U := by
  classical
  intro x hx; apply DifferentiableAt.differentiableWithinAt
  have dg := hg.differentiableAt (ho.mem_nhds hx)
  by_cases z : g x = 0
  · obtain ⟨W,hW,C,hC⟩ := hb x hx
    have og : g =O[𝓝 x] (fun y => y-x) := by simpa [z] using dg.isBigO_sub
    have lg : g =o[𝓝 x] (fun _ => (1:ℝ)) := (isLittleO_one_iff ℝ).mpr (by simpa [z] using dg.continuousAt.tendsto)
    have bounded : (fun y => f y^m*g y) =O[𝓝 x] g := by
      apply IsBigO.of_bound ((max C 0)^m)
      filter_upwards [hW, ho.mem_nhds hx] with y hyW hyU
      by_cases gy : g y = 0
      · simp [gy]
      rw [norm_mul,norm_pow]; exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) ((hC y ⟨hyW,hyU,gy⟩).trans (le_max_left _ _)) _) (norm_nonneg _)
    apply (HasFDerivAt.of_isLittleO (f':=0) ?_).differentiableAt
    apply isLittleO_norm_right.mp
    simpa [z,pow_two,mul_assoc] using (bounded.trans_isLittleO lg).mul_isBigO og.norm_right
  · have nh := inter_mem (ho.mem_nhds hx) (dg.continuousAt.eventually_ne z)
    exact ((hf.differentiableAt nh).pow m).mul (dg.pow 2)

private noncomputable def toHol {n : ℕ} {p : Fin n → ℂ} (v : (Fin n → ℂ) → ℂ) (d : ∀ᶠ y in 𝓝 p, DifferentiableAt ℂ v y) : GermRing n p := ⟨(v : (𝓝 p).Germ ℂ),v,d,rfl⟩
private lemma local_quotient {n : ℕ} {p : Fin n → ℂ} {g f : (Fin n → ℂ) → ℂ} (hn : ∃ᶠ y in 𝓝 p, g y ≠ 0) (dg : ∀ᶠ y in 𝓝 p, DifferentiableAt ℂ g y) (dh : ∀ m : ℕ, ∀ᶠ y in 𝓝 p, DifferentiableAt ℂ (fun z => f z^m*g z^2) y) : ∃ H : (Fin n → ℂ) → ℂ, (∀ᶠ y in 𝓝 p, DifferentiableAt ℂ H y) ∧ ∀ᶠ y in 𝓝 p, g y ≠ 0 → H y = f y := by
  obtain ⟨dom,uf⟩ := germRing_ufd n p; letI := dom; letI := uf
  let b := toHol (fun y => g y^2) (dg.mono (fun _ hy => hy.pow 2))
  let A (m : ℕ) := toHol (fun z => f z^m*g z^2) (dh m)
  have bn : b ≠ 0 := by
    intro e; have h : (fun y => g y^2) =ᶠ[𝓝 p] (fun _ => 0) := Germ.coe_eq.mp (congrArg Subtype.val e)
    exact hn (h.mono (fun y hy => by simpa using hy))
  have ident (m : ℕ) : (A 1)^m*b = b^m*A m := by
    apply Subtype.ext; apply Germ.coe_eq.mpr; apply Eventually.of_forall; intro y
    change (f y^1*g y^2)^m*g y^2 = (g y^2)^m*(f y^m*g y^2); ring
  obtain ⟨w,eq⟩ := clear_powers (A 1) b bn (fun m => ⟨A m,ident m⟩)
  obtain ⟨H,dH,rep⟩ := w.property
  have ev : (fun y => f y^1*g y^2) =ᶠ[𝓝 p] (fun y => g y^2 * H y) := by
    apply Germ.coe_eq.mp; change (A 1).val = b.val * (H : (𝓝 p).Germ ℂ); rw [rep]; exact congrArg Subtype.val eq
  refine ⟨H,dH,ev.mono ?_⟩; intro y hy ne; simp only [pow_one] at hy; exact (mul_left_cancel₀ (pow_ne_zero 2 ne) (by simpa only [mul_comm (f y)] using hy.symm))

private lemma agree_at {X : Type*} [TopologicalSpace X] {p : X} {g f h : X → ℂ} (dense : ∃ᶠ y in 𝓝 p, g y ≠ 0) (cf : ContinuousAt f p) (ch : ContinuousAt h p) (e : ∀ᶠ y in 𝓝 p, g y ≠ 0 → f y = h y) : f p = h p := by
  by_contra ne; have off := (cf.sub ch).eventually_ne (sub_ne_zero.mpr ne)
  exact dense (by filter_upwards [off,e] with y hy ey; intro nz; exact hy (sub_eq_zero.mpr (ey nz)))

theorem solution {n : ℕ} (U : Set (Fin n → ℂ)) (hUo : IsOpen U) (hUc : IsConnected U) (g : (Fin n → ℂ) → ℂ) (hg : DifferentiableOn ℂ g U) (hg0 : ∃ z ∈ U, g z ≠ 0) (f : (Fin n → ℂ) → ℂ) (hf : DifferentiableOn ℂ f (U \ g ⁻¹' {0})) (hfb : IsLocallyBoundedIn f U (g ⁻¹' {0})) : ∃ F : (Fin n → ℂ) → ℂ, DifferentiableOn ℂ F U ∧ EqOn F f (U \ g ⁻¹' {0}) ∧ ∀ G : (Fin n → ℂ) → ℂ, DifferentiableOn ℂ G U → EqOn G f (U \ g ⁻¹' {0}) → EqOn G F U := by
  classical
  have dense (p) (hp : p ∈ U) : ∃ᶠ y in 𝓝 p, g y ≠ 0 := by
    intro nd; push_neg at nd
    obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp (inter_mem nd (hUo.mem_nhds hp)); obtain ⟨x,hx,nz⟩ := hg0
    exact nz (LeblSCV.Holomorphic.identity_theorem hUo hUc (hol_of_diff hUo hg) isOpen_ball (nonempty_ball.mpr hr) (fun y hy => (sub hy).2) (fun y hy => (sub hy).1) x hx)
  have hood (p) (hp : p ∈ U) : ∀ᶠ y in 𝓝 p, y ∈ U := hUo.mem_nhds hp
  have loc (p) (hp : p ∈ U) := local_quotient (f:=f) (dense p hp) ((hood p hp).mono fun y hy => hg.differentiableAt (hUo.mem_nhds hy)) (fun m => (hood p hp).mono fun y hy => (damped_diff hUo hg hf hfb m).differentiableAt (hUo.mem_nhds hy))
  choose L dL eL using loc
  let F (y : Fin n → ℂ) := if hy : y ∈ U then L y hy y else 0
  have df : DifferentiableOn ℂ F U := by
    intro p hp; apply DifferentiableAt.differentiableWithinAt; apply ((dL p hp).self_of_nhds).congr_of_eventuallyEq
    filter_upwards [hUo.mem_nhds hp,dL p hp,(eL p hp).eventually_nhds] with y hy dp ep; simp only [F,dif_pos hy]
    exact agree_at (dense y hy) ((dL y hy).self_of_nhds.continuousAt) dp.continuousAt (by filter_upwards [eL y hy,ep] with z ez ex nz; rw [ez nz,ex nz])
  have eq : EqOn F f (U \ g ⁻¹' {0}) := by intro y hy; simpa [F,hy.1] using (eL y hy.1).self_of_nhds hy.2
  refine ⟨F,df,eq,?_⟩; intro G dG eG y hy
  apply agree_at (dense y hy) (dG.differentiableAt (hUo.mem_nhds hy)).continuousAt (df.differentiableAt (hUo.mem_nhds hy)).continuousAt
  filter_upwards [hUo.mem_nhds hy] with z hz nz; exact (eG ⟨hz,nz⟩).trans (eq ⟨hz,nz⟩).symm
