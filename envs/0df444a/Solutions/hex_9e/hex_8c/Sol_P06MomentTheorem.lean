-- Prove2me | solution 1 for P06MomentTheorem
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-15T01:14:31.996093+00:00
-- url     : https://prove2.me/submissions/030f92c3-9ac5-489b-8b14-a7b9fa03f614

module
public import Definitions.hex_ff.hex_be.Def_P06MomentResult
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.IntervalCases

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 650000
noncomputable section
namespace CubicBox
open MeasureTheory

private def box (u v : ℝ) := (Set.Ioc u v).indicator (fun _ => (1:ℝ))
private def band (b c w : ℝ) := fun x =>
  box w 1 x + box (-c) (-b) x - box (-1) (-w) x - box b c x
private def poly (b c : ℝ) := fun x => x^3-(b^2+b*c+c^2)*x
private def lag (A g : ℝ) (f : ℝ → ℝ) := fun x => x^3*f x - A*(x^1*f x) - g*|f x|

private theorem boxInt (u v : ℝ) : IntervalIntegrable (box u v) volume (-1) 1 :=
  intervalIntegrable_iff.mpr ((integrableOn_const (by simp)).indicator measurableSet_Ioc)
private theorem pw {f : ℝ → ℝ} (hf : IntervalIntegrable f volume (-1) 1) (k : ℕ) :
    IntervalIntegrable (fun x => x^k*f x) volume (-1) 1 :=
  hf.continuousOn_mul (by fun_prop)

private theorem integrateBox {u v : ℝ} (hl : -1 ≤ u) (hu : u ≤ v) (hr : v ≤ 1) (k : ℕ) :
    (∫ x in (-1:ℝ)..1, x^k * box u v x) = (v^(k+1)-u^(k+1))/((k:ℝ)+1) := by
  have h : (fun x => x^k * box u v x) = (Set.Ioc u v).indicator (fun x => x^k) := by
    funext x;by_cases e : x ∈ Set.Ioc u v <;> simp [box,e]
  have sub := Set.Ioc_subset_Ioc hl hr
  rw [h,intervalIntegral.integral_of_le (by norm_num : (-1:ℝ)≤1),
    MeasureTheory.integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
    Set.inter_eq_self_of_subset_left sub,← intervalIntegral.integral_of_le hu,integral_pow]

variable {b c w : ℝ}
private theorem bandInt (b c w : ℝ) : IntervalIntegrable (band b c w) volume (-1) 1 :=
  (((boxInt _ _).add (boxInt _ _)).sub (boxInt _ _)).sub (boxInt _ _)

private theorem moment (hb : 0≤b) (hbc : b≤c) (hcw : c≤w) (hw : w≤1) (k : ℕ) :
    densityMoment (band b c w) k =
      (1^(k+1)-w^(k+1))/((k:ℝ)+1) + ((-b)^(k+1)-(-c)^(k+1))/((k:ℝ)+1)
        - ((-w)^(k+1)-(-1)^(k+1))/((k:ℝ)+1) - (c^(k+1)-b^(k+1))/((k:ℝ)+1) := by
  unfold densityMoment band
  simp only [mul_sub,mul_add]
  rw [intervalIntegral.integral_sub (((pw (boxInt _ _) k).add (pw (boxInt _ _) k)).sub (pw (boxInt _ _) k)) (pw (boxInt _ _) k),
    intervalIntegral.integral_sub ((pw (boxInt _ _) k).add (pw (boxInt _ _) k)) (pw (boxInt _ _) k),
    intervalIntegral.integral_add (pw (boxInt _ _) k) (pw (boxInt _ _) k),
    integrateBox (by linarith : -1≤w) hw le_rfl,
    integrateBox (by linarith : -1≤ -c) (neg_le_neg hbc) (by linarith),
    integrateBox le_rfl (by linarith : -1≤ -w) (by linarith),
    integrateBox (by linarith : -1≤b) hbc (by linarith)]

private theorem casesBand (hb : 0≤b) (hbc : b≤c) (hcw : c≤w) (hw : w≤1) (x : ℝ) :
    |band b c w x| ≤ 1 ∧ |band b c w x| =
      box w 1 x + box (-c) (-b) x + box (-1) (-w) x + box b c x := by
  unfold band box
  simp only [Set.indicator,Set.mem_Ioc]
  split_ifs <;> norm_num <;> linarith

private theorem area (hb : 0≤b) (hbc : b≤c) (hcw : c≤w) (hw : w≤1) :
    densityMass (band b c w) = 2*(1-w+c-b) := by
  have area' {u v : ℝ} (l : -1≤u) (m : u≤v) (r : v≤1) :
      (∫ x in (-1:ℝ)..1, box u v x) = v-u := by simpa using integrateBox l m r 0
  have e : (fun x => |band b c w x|) = (fun x =>
      box w 1 x + box (-c) (-b) x + box (-1) (-w) x + box b c x) :=
    funext fun x => (casesBand hb hbc hcw hw x).2
  unfold densityMass
  rw [e,intervalIntegral.integral_add (((boxInt _ _).add (boxInt _ _)).add (boxInt _ _)) (boxInt _ _),
    intervalIntegral.integral_add ((boxInt _ _).add (boxInt _ _)) (boxInt _ _),
    intervalIntegral.integral_add (boxInt _ _) (boxInt _ _),area' (by linarith : -1≤w) hw le_rfl,
    area' (by linarith : -1≤ -c) (neg_le_neg hbc) (by linarith),
    area' le_rfl (by linarith : -1≤ -w) (by linarith), area' (by linarith : -1≤b) hbc (by linarith)]
  ring

private theorem scalar {p g y : ℝ} (hg : 0 ≤ g) (hy : |y|≤1) :
    (p ≤ -g → p*y-g*|y| ≤ p*(-1)-g*|(-1:ℝ)|) ∧
    (g ≤ p → p*y-g*|y| ≤ p*1-g*|(1:ℝ)|) ∧
    (-g ≤ p → p ≤ g → p*y-g*|y| ≤ p*0-g*|(0:ℝ)|) := by
  have yl := (abs_le.mp hy).1
  have yr := (abs_le.mp hy).2
  refine ⟨fun h => ?_,fun h => ?_,fun l h => ?_⟩
  · rw [abs_neg,abs_one];nlinarith [mul_nonneg (by linarith : 0 ≤ -g-p) (by linarith : 0 ≤ y+1),
      mul_le_mul_of_nonneg_left (neg_le_abs y) hg]
  · rw [abs_one];nlinarith [mul_nonneg (by linarith : 0≤p-g) (by linarith : 0≤1-y),
      mul_le_mul_of_nonneg_left (le_abs_self y) hg]
  · simp only [abs_zero,mul_zero,sub_self]
    rcases le_total 0 y with u|u
    · rw [abs_of_nonneg u];nlinarith
    · rw [abs_of_nonpos u];nlinarith

private theorem dual (hb : 0≤b) (hbc : b≤c) (hcw : c≤w) (h : w=b+c)
    (x y : ℝ) (hx : x ∈ Set.Ioo (-1:ℝ) 1) (hy : |y|≤1) :
    poly b c x*y - b*c*w*|y| ≤ poly b c x*band b c w x - b*c*w*|band b c w x| := by
  have hc := hb.trans hbc
  have hw' := hc.trans hcw
  have plus : poly b c x+b*c*w=(x-b)*(x-c)*(x+w) := by rw [h];unfold poly;ring
  have minus : poly b c x-b*c*w=(x+b)*(x+c)*(x-w) := by rw [h];unfold poly;ring
  obtain ⟨n,p,z⟩ := scalar (p:=poly b c x) (g:=b*c*w) (by positivity) hy
  obtain ⟨xl,xr⟩ := hx
  by_cases e : x ≤ -w
  · have t : band b c w x = -1 := by
      simp [band,box,Set.mem_Ioc,xl,e,show ¬w<x by linarith,show ¬ -c<x by linarith,show ¬b<x by linarith]
    rw [t];apply n;linarith only [plus,mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg_of_nonpos_of_nonpos (by linarith : x-b≤0) (by linarith : x-c≤0)) (by linarith : x+w≤0)]
  by_cases a : x ≤ -c
  · have t : band b c w x = 0 := by
      simp [band,box,Set.mem_Ioc,e,show ¬w<x by linarith,show ¬ -c<x by linarith,show ¬b<x by linarith]
    rw [t];apply z
    · linarith only [plus,mul_nonneg (mul_nonneg_of_nonpos_of_nonpos
        (by linarith : x-b≤0) (by linarith : x-c≤0)) (by linarith : 0≤x+w)]
    · linarith only [minus,mul_nonpos_of_nonneg_of_nonpos (mul_nonneg_of_nonpos_of_nonpos
        (by linarith : x+b≤0) (by linarith : x+c≤0)) (by linarith : x-w≤0)]
  by_cases j : x ≤ -b
  · have t : band b c w x = 1 := by
      simp [band,box,Set.mem_Ioc,e,show ¬w<x by linarith,show -c<x by linarith,j,show ¬b<x by linarith]
    rw [t];apply p;linarith only [minus,mul_nonneg_of_nonpos_of_nonpos
      (mul_nonpos_of_nonpos_of_nonneg (by linarith : x+b≤0) (by linarith : 0≤x+c)) (by linarith : x-w≤0)]
  by_cases k : x ≤ b
  · have t : band b c w x = 0 := by
      simp [band,box,Set.mem_Ioc,e,show ¬w<x by linarith,j,show ¬b<x by linarith]
    rw [t];apply z
    · linarith only [plus,mul_nonneg (mul_nonneg_of_nonpos_of_nonpos
        (by linarith : x-b≤0) (by linarith : x-c≤0)) (by linarith : 0≤x+w)]
    · linarith only [minus,mul_nonpos_of_nonneg_of_nonpos (mul_nonneg
        (by linarith : 0≤x+b) (by linarith : 0≤x+c)) (by linarith : x-w≤0)]
  by_cases l : x ≤ c
  · have t : band b c w x = -1 := by
      simp [band,box,Set.mem_Ioc,e,show ¬w<x by linarith,j,show b<x by linarith,l]
    rw [t];apply n;linarith only [plus,mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by linarith : 0≤x-b) (by linarith : x-c≤0)) (by linarith : 0≤x+w)]
  by_cases m : x ≤ w
  · have t : band b c w x = 0 := by
      simp [band,box,Set.mem_Ioc,e,show ¬w<x by linarith,j,l]
    rw [t];apply z
    · linarith only [plus,mul_nonneg (mul_nonneg
        (by linarith : 0≤x-b) (by linarith : 0≤x-c)) (by linarith : 0≤x+w)]
    · linarith only [minus,mul_nonpos_of_nonneg_of_nonpos (mul_nonneg
        (by linarith : 0≤x+b) (by linarith : 0≤x+c)) (by linarith : x-w≤0)]
  · have t : band b c w x = 1 := by
      simp [band,box,Set.mem_Ioc,e,show w<x by linarith,xr.le,j,l]
    rw [t];apply p;linarith only [minus,mul_nonneg
      (mul_nonneg (by linarith : 0≤x+b) (by linarith : 0≤x+c)) (by linarith : 0≤x-w)]

variable {f : ℝ → ℝ} {t H M T : ℝ} {m : ℕ}

private theorem lagrange (A g : ℝ) (hf : IntervalIntegrable f volume (-1) 1) :
    IntervalIntegrable (lag A g f) volume (-1) 1 ∧
    (∫ x in (-1:ℝ)..1, lag A g f x) = densityMoment f 3 - A*densityMoment f 1 - g*densityMass f := by
  refine ⟨((pw hf 3).sub ((pw hf 1).const_mul A)).sub (hf.abs.const_mul g),?_⟩
  unfold lag
  rw [intervalIntegral.integral_sub ((pw hf 3).sub ((pw hf 1).const_mul A)) (hf.abs.const_mul g),
      intervalIntegral.integral_sub (pw hf 3) ((pw hf 1).const_mul A),
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul];rfl

private theorem compare (hb : 0≤b) (hbc : b≤c) (hcw : c≤w) (hw : w≤1) (h : w=b+c)
    (bg : FeasibleDensity 3 t (band b c w)) (hf : FeasibleDensity 3 t f) :
    densityMoment f 3 ≤ densityMoment (band b c w) 3 := by
  let A := b^2+b*c+c^2
  let g := b*c*w
  obtain ⟨i,l⟩ := lagrange A g (intervalIntegrable_iff.mpr hf.2.2.2)
  obtain ⟨j,r⟩ := lagrange A g (bandInt b c w)
  have mono : (∫ x in (-1:ℝ)..1, lag A g f x) ≤ (∫ x in (-1:ℝ)..1, lag A g (band b c w) x) := by
    apply intervalIntegral.integral_mono_on_of_le_Ioo (by norm_num) i j
    intro x hx
    have m := dual hb hbc hcw h x (f x) hx (hf.1 x ⟨hx.1.le,hx.2.le⟩)
    unfold lag A g;unfold poly at m;simpa only [sub_mul,mul_assoc,pow_one] using m
  rw [l,r,bg.2.1,hf.2.1,hf.2.2.1 1 (by decide),bg.2.2.1 1 (by decide)] at mono
  linarith

private theorem normalized (ht : 0 ≤ t) (ht' : t ≤ 2) :
    ∃ z, FeasibleDensity 3 t z ∧ densityMoment z 3 = t/4-t^2/16 ∧
    ∀ f, FeasibleDensity 3 t f → densityObjective 3 f ≤ densityMoment z 3 := by
  let s := t/2
  have hs : 0≤s := by unfold s;linarith
  have hs' : s≤1 := by unfold s;linarith
  let b := (1-s)/2
  have hb : 0≤b := by unfold b;linarith
  have h2 : 2*b ≤ 1 := by unfold b;linarith
  let polyW := fun w : ℝ => w^2 + (w-2*b)*w
  have cf : Continuous polyW := by unfold polyW;fun_prop
  obtain ⟨w,⟨lo,hw⟩,e⟩ := intermediate_value_Icc h2 cf.continuousOn
    (show (1:ℝ) ∈ Set.Icc (polyW (2*b)) (polyW 1) from by unfold polyW; constructor <;> nlinarith)
  let c := w-b
  have hbc : b ≤ c := by unfold c;linarith
  have hcw : c ≤ w := by unfold c;linarith
  have h : w = b+c := by unfold c;ring
  have moments := moment hb hbc hcw hw
  have bg : FeasibleDensity 3 t (band b c w) := by
    refine ⟨fun x _ => (casesBand hb hbc hcw hw x).1, ?_,?_,intervalIntegrable_iff.mp (bandInt _ _ _)⟩
    · rw [area hb hbc hcw hw];unfold c b s;ring
    · intro k hk
      rw [moments]
      interval_cases k
      · norm_num;ring
      · unfold polyW at e;unfold c;norm_num;nlinarith
      · norm_num;ring
  refine ⟨_,bg,?_,?_⟩
  · rw [moments 3]
    unfold polyW b s at e
    unfold c b s
    norm_num
    linear_combination (-( (t/2)^2 + (t/2)*w - 2*(t/2) + 2*w^2 - w + 2)/4) * e
  · intro f hf
    have neg (k : ℕ) : densityMoment (fun x => -f x) k = -densityMoment f k := by
      simp only [densityMoment,mul_neg,intervalIntegral.integral_neg]
    have fn : FeasibleDensity 3 t (fun x => -f x) := by
      refine ⟨fun x hx => by simpa using hf.1 x hx,?_,fun k hk => ?_,
        intervalIntegrable_iff.mp (intervalIntegrable_iff.mpr hf.2.2.2).neg⟩
      · simpa [densityMass] using hf.2.1
      · rw [neg,hf.2.2.1 k hk,neg_zero]
    have low := compare hb hbc hcw hw h bg fn
    rw [neg] at low
    exact abs_le.mpr ⟨by linarith,compare hb hbc hcw hw h bg hf⟩

private def unit (H M : ℝ) (f : ℝ → ℝ) := fun x => M⁻¹ * f (H*x)

private theorem power_rule (h : 0<H) (a : 0<M) (f : ℝ → ℝ) (k : ℕ) :
    (∫ x in -H..H, x^k * f x) = M*H^(k+1) * densityMoment (unit H M f) k := by
  have e := intervalIntegral.smul_integral_comp_mul_left
    (a:=(-1:ℝ)) (b:=1) (fun x => x^k * f x) H
  simp only [smul_eq_mul,mul_neg,mul_one] at e
  rw [← e,densityMoment,pow_succ,show M*(H^k*H)=H*(M*H^k) by ring,mul_assoc H]
  apply congrArg (H*·)
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro x _;change (H*x)^k*f (H*x)=M*H^k*(x^k*(M⁻¹*f (H*x)))
  rw [mul_pow];field_simp

private theorem mass_rule (_h : 0<H) (a : 0<M) (f : ℝ → ℝ) :
    (∫ x in -H..H, |f x|) = M*H * densityMass (unit H M f) := by
  have e := intervalIntegral.smul_integral_comp_mul_left
    (a:=(-1:ℝ)) (b:=1) (fun x => |f x|) H
  simp only [smul_eq_mul,mul_neg,mul_one] at e
  rw [← e,densityMass,mul_comm M H,mul_assoc H]
  apply congrArg (H*·)
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro x _;change |f (H*x)|=M*|M⁻¹*f (H*x)|
  rw [abs_mul,abs_inv,abs_of_pos a];field_simp

private theorem feasible_iff (h : 0<H) (a : 0<M) (f : ℝ → ℝ) :
    Physical m H M T f ↔ FeasibleDensity m (T/(M*H)) (unit H M f) := by
  have e : IntervalIntegrable (fun x => f (H*x)) volume (-1) 1 ↔ IntervalIntegrable f volume (-H) H := by
    simpa [h.ne'] using (IntervalIntegrable.comp_mul_left_iff (f:=f) (a:= -H) (b:=H) h.ne')
  constructor
  · rintro ⟨r,mm,z,hf⟩
    refine ⟨?_,?_,?_,intervalIntegrable_iff.mp ((e.mpr hf).const_mul M⁻¹)⟩
    · intro x hx
      obtain ⟨l,u⟩ := hx
      have b := r (H*x) ⟨by nlinarith,by nlinarith⟩
      unfold unit;rw [abs_mul,abs_inv,abs_of_pos a,inv_mul_le_iff₀ a,mul_one];exact b
    · rw [← mm,mass_rule h a,mul_div_cancel_left₀ _ (by positivity)]
    · intro k lk
      have u := z k lk;rw [power_rule h a] at u
      exact (mul_eq_zero.mp u).resolve_left (by positivity)
  · rintro ⟨r,mm,z,hf⟩
    refine ⟨?_,?_,?_,?_⟩
    · intro x hx
      obtain ⟨l,u⟩ := hx
      have b := r (x/H) ⟨(le_div_iff₀ h).mpr (by linarith),(div_le_iff₀ h).mpr (by linarith)⟩
      unfold unit at b;rw [mul_div_cancel₀ _ h.ne',abs_mul,abs_inv,abs_of_pos a,inv_mul_le_iff₀ a,mul_one] at b
      exact b
    · rw [mass_rule h a,mm,mul_div_cancel₀ _ (by positivity)]
    · intro k hk;rw [power_rule h a,z k hk,mul_zero]
    · apply e.mp
      have b := (intervalIntegrable_iff.mpr hf).const_mul M
      simpa [unit,← mul_assoc,a.ne'] using b

private theorem objective (h : 0<H) (a : 0<M) (f : ℝ → ℝ) :
    |∫ x in -H..H, x^m * f x| = M*H^(m+1) * densityObjective m (unit H M f) := by
  rw [power_rule h a,abs_mul,abs_of_pos (by positivity : 0<M*H^(m+1)),densityObjective]


private theorem sharpAll (h : 0 < H) (a : 0 < M) (lo : 0 ≤ T) (hi : T ≤ 2*M*H) :
    Sharp H M T := by
  have t0 : 0 ≤ T/(M*H) := by positivity
  have t1 : T/(M*H) ≤ 2 := (div_le_iff₀ (by positivity : 0<M*H)).mpr (by linarith)
  obtain ⟨f,hf,eq,ub⟩ := normalized t0 t1
  have exactScale : M*H^(3+1)*densityMoment f 3 = H^3*T/4 - H^2*T^2/(16*M) := by
    rw [eq];field_simp;ring
  let g := fun x => M*f (x/H)
  have inv : unit H M g=f := by
    funext x;unfold unit g;rw [mul_div_cancel_left₀ _ h.ne',inv_mul_cancel_left₀ a.ne']
  have hg := (feasible_iff h a g (m:=3) (T:=T)).mpr (inv.symm ▸ hf)
  constructor
  · refine ⟨g,hg,?_⟩
    have nonneg := (abs_nonneg (densityMoment f 3)).trans (ub f hf)
    rw [objective h a,inv,densityObjective,abs_of_nonneg nonneg,exactScale]
  · rintro y ⟨k,hk,rfl⟩
    rw [objective h a,← exactScale]
    exact mul_le_mul_of_nonneg_left (ub _ ((feasible_iff h a k).mp hk)) (by positivity)
end CubicBox
end

theorem solution : ∀ H M T : ℝ, 0 < H → 0 < M → 0 ≤ T → T ≤ 2*M*H → CubicBox.Sharp H M T := by
  exact fun _ _ _ h a lo hi => CubicBox.sharpAll h a lo hi
