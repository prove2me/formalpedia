-- Prove2me | solution 1 for SwitchbackFLD.two_price_indistinguishable_populations
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T18:24:37.033705+00:00
-- url     : https://prove2.me/submissions/4187fa8d-b585-4abe-a4a9-fd1724b6dc69

import Definitions.hex_34.hex_96.Def_SwitchbackFLD_Estimators
import Theorems.hex_29.hex_82.Thm_SwitchbackFLD_exists_bounded_optimal_value
import Mathlib
open SwitchbackFLD Filter Topology MeasureTheory ProbabilityTheory

section
variable {K : ℕ} {q : Fin (K+1) → ℝ} (hq : ∀ i, 0 < q i) (hs : ∑ i, q i = 1)
include hq hs in
private theorem avg_bound (a b : Fin (K+1) → ℝ) {r : ℝ} (hr : ∀ i, |a i - b i| ≤ r) :
    |(∑ i, q i * a i) - ∑ i, q i * b i| ≤ r := by
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i, |q i * a i - q i * b i| := Finset.abs_sum_le_sum_abs ..
    _ ≤ ∑ i, q i * r := Finset.sum_le_sum fun i _ => by
      rw [← mul_sub, abs_mul, abs_of_pos (hq i)]
      exact mul_le_mul_of_nonneg_left (hr i) (hq i).le
    _ = _ := by rw [← Finset.sum_mul, hs, one_mul]
end

private theorem perpetual_scalar {K : ℕ} (S q : Fin (K+1) → ℝ) (hq : ∀ i, 0 < q i)
    (hs : ∑ i, q i = 1) (γ v : ℝ) (hg : 0 ≤ γ) (hg1 : γ < 1) :
    ∃ w : ℝ, w = γ * ∑ i, q i * max (v - S i) w ∧
      ∀ p : ℝ, w ≤ v-p ↔ p + optionValue S q γ p ≤ v := by
  let f (w : ℝ) := γ * ∑ i, q i * max (v - S i) w
  have lip (x y : ℝ) : |f x - f y| ≤ γ * |x - y| := by
    unfold f
    rw [← mul_sub, abs_mul, abs_of_nonneg hg]
    exact mul_le_mul_of_nonneg_left (avg_bound hq hs _ _ fun i => by
      simpa [max_comm] using abs_max_sub_max_le_abs x y (v - S i)) hg
  have hf : ContractingWith ⟨γ,hg⟩ f :=
    ⟨hg1, LipschitzWith.of_dist_le_mul fun x y => lip x y⟩
  let w := hf.fixedPoint f
  have hw : f w = w := hf.fixedPoint_isFixedPt
  refine ⟨w, hw.symm, fun p => ?_⟩
  have test : w ≤ v-p ↔ f (v-p) ≤ v-p := by
    have l := lip w (v-p)
    rw [hw] at l
    constructor
    · intro h
      rw [abs_of_nonpos (sub_nonpos.mpr h)] at l
      linarith [neg_le_abs (w - f (v-p)), mul_nonneg (sub_nonneg.mpr hg1.le) (sub_nonneg.mpr h)]
    · intro h
      by_contra! h'
      rw [abs_of_pos (sub_pos.mpr h')] at l
      linarith [le_abs_self (w - f (v-p)), mul_pos (sub_pos.mpr hg1) (sub_pos.mpr h')]
  rw [test]
  have m (i) : max (v-S i) (v-p) = (v-p) + max (p-S i) 0 := by
    rcases le_total (S i) p with h|h <;> simp [max_def] <;> split_ifs <;> linarith
  unfold f optionValue
  simp_rw [m, mul_add]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, hs, one_mul, div_mul_eq_mul_div]
  constructor
  · intro h
    apply (le_sub_iff_add_le').mp
    apply (div_le_iff₀ (sub_pos.mpr hg1)).mpr
    linarith only [h]
  · intro h
    have := (div_le_iff₀ (sub_pos.mpr hg1)).mp ((le_sub_iff_add_le').mpr h)
    linarith only [this]

noncomputable def iidPost {K : ℕ} (S : Fin (K+1) → ℝ) (q : Set.Icc (0:ℝ) 1) : PostBelief where
  κ n := Kernel.const (Hist n) (bernoulliMeasure ((S (Fin.last K)).toNNReal,true) ((S 0).toNNReal,true) q)
  isMarkov _ := inferInstance

private theorem iid_cont {S : Fin 2 → ℝ} {q : Set.Icc (0:ℝ) 1} {d γ : ℝ}
    {J : (n : ℕ) → Hist n → ℝ} {n : ℕ} (h : Hist n) :
    let j (i : Fin 2) (flag : Bool) := J _ (Fin.snoc (α := fun _ => Entry) h ((S i).toNNReal,flag))
    let m (flag : Bool) := (1-(q:ℝ)) * j 0 flag + (q:ℝ) * j 1 flag
    contValue S (twoQ q) d γ (iidPost S q) J h =
      γ * (if Ongoing h then (1-d)*m false + d*m true else m true) := by
  intro j m
  simp [contValue,iidPost,Kernel.const_apply,integral_bernoulliMeasure,twoQ,Fin.sum_univ_two,m,j,smul_eq_mul,add_comm,show Fin.last 1 = (1:Fin 2) by decide] <;> split_ifs <;> ring

theorem iid_rule (S : Fin 2 → ℝ) (hS : ∀ i, 0 ≤ S i) (q : Set.Icc (0:ℝ) 1)
    (hq : 0 < (q:ℝ) ∧ (q:ℝ)<1) (d v γ : ℝ) (hd : d ∈ Set.Icc 0 1)
    (hv : 0 ≤ v) (hg : 0 ≤ γ) (hg1 : γ<1) {n} (h : Hist (n+1)) :
    Buys S (twoQ q) d v γ (iidPost S q) h ↔
      let p := ((h (Fin.last n)).1 : ℝ)
      p + optionValue S (twoQ q) γ p ≤ v := by
  let Q := twoQ (q:ℝ)
  have pos (i) : 0 < Q i := by
    fin_cases i
    · exact sub_pos.mpr hq.2
    · exact hq.1
  have sumQ : ∑ i, Q i = 1 := by simp [Q,twoQ,Fin.sum_univ_two]
  obtain ⟨w,hw,test⟩ := perpetual_scalar S Q pos sumQ γ v hg hg1
  let avg (x y : ℝ) := (1-(q:ℝ))*x + (q:ℝ)*y
  let base := avg (max (v-S 0) w) (max (v-S 1) w)
  have hbase : γ*base = w := by simpa [base,avg,Q,twoQ,Fin.sum_univ_two] using hw.symm
  have blend (p a b c R : ℝ) (hp : p ∈ Set.Icc 0 1) (ha : |a-c|≤R) (hb : |b-c|≤R) :
      |(1-p)*a+p*b-c| ≤ R := by
    rw [abs_le] at *
    constructor <;> nlinarith [mul_nonneg (sub_nonneg.mpr hp.2) (sub_nonneg.mpr ha.1),
      mul_nonneg hp.1 (sub_nonneg.mpr hb.1),mul_nonneg (sub_nonneg.mpr hp.2) (sub_nonneg.mpr ha.2),
      mul_nonneg hp.1 (sub_nonneg.mpr hb.2)]
  have weighted (a b c e R : ℝ) (ha : |a-c|≤R) (hb : |b-e|≤R) :
      |avg a b - avg c e| ≤ R := by
    have hh := blend q (a-c) (b-e) 0 R q.2 (by simpa using ha) (by simpa using hb)
    convert hh using 2 <;> unfold avg <;> ring
  have unique {J} (hJ : IsOptimalValue S Q d v γ (iidPost S q) J) {m} (z : Hist m) :
      contValue S Q d γ (iidPost S q) J z = w := by
    obtain ⟨M,hM⟩ := hJ.2.1
    have bd (k : ℕ) : ∀ {l} (y : Hist l), |contValue S Q d γ (iidPost S q) J y - w| ≤ γ^k*(γ*M+|w|) := by
      induction k with
      | zero =>
        intro l y
        rw [iid_cont,pow_zero,one_mul]
        apply (abs_sub ..).trans
        apply add_le_add _ le_rfl
        rw [abs_mul,abs_of_nonneg hg]
        apply mul_le_mul_of_nonneg_left _ hg
        have hb (flag : Bool) := blend q (J _ (Fin.snoc (α := fun _ => Entry) y ((S 0).toNNReal,flag)))
          (J _ (Fin.snoc (α := fun _ => Entry) y ((S 1).toNNReal,flag))) 0 M q.2 (by simpa using hM _ _) (by simpa using hM _ _)
        simp only [sub_zero] at hb
        split_ifs
        · simpa using blend d _ _ 0 M hd (by simpa only [sub_zero] using hb false) (by simpa only [sub_zero] using hb true)
        · exact hb true
      | succ k ih =>
        intro l y
        let Jf (i : Fin 2) (flag : Bool) := J _ (Fin.snoc (α := fun _ => Entry) y ((S i).toNNReal,flag))
        have hj (i : Fin 2) (flag : Bool) : |Jf i flag - max (v-S i) w| ≤ γ^k*(γ*M+|w|) := by
          let z' := Fin.snoc (α := fun _ => Entry) y ((S i).toNNReal,flag)
          have eq := hJ.2.2 l z'
          simp only [z',Fin.snoc_last, Real.coe_toNNReal _ (hS i)] at eq
          dsimp only [Jf]; rw [eq]
          exact (by simpa only [max_comm (v-S i)] using abs_max_sub_max_le_abs (contValue S Q d γ (iidPost S q) J z') w (v-S i) :
              |max (v-S i) (contValue S Q d γ (iidPost S q) J z') - max (v-S i) w| ≤ _).trans (ih z')
        have hh (f : Bool) := weighted _ _ _ _ _ (hj 0 f) (hj 1 f)
        rw [iid_cont]
        conv_lhs => rw [← hbase, ← mul_sub, abs_mul, abs_of_nonneg hg]
        rw [← show γ*(γ^k*(γ*M+|w|)) = γ^(k+1)*(γ*M+|w|) by ring]
        apply mul_le_mul_of_nonneg_left _ hg
        split_ifs
        · exact blend d _ _ base _ hd (hh false) (hh true)
        · exact hh true
    have lim := (tendsto_pow_atTop_nhds_zero_of_lt_one hg hg1).mul_const (γ*M+|w|)
    exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm (by simpa using le_of_tendsto_of_tendsto' tendsto_const_nhds lim (fun k => bd k z)) (abs_nonneg _)))
  rw [← test]
  constructor
  · rintro ⟨J,hJ,hb⟩; rw [← unique hJ h]; exact hb
  · intro hb
    obtain ⟨J,hJ,_⟩ := exists_bounded_optimal_value S Q (fun i => (pos i).le) sumQ d v γ hd hv ⟨hg,hg1.le⟩ (iidPost S q)
    exact ⟨J,hJ,by rwa [unique hJ h]⟩
open Set Filter Topology
namespace SwitchbackFLD.Nonidentification

-- Smooth interpolation between a locally affine demand and the two tails.
noncomputable def smoothDemand (V p r c s : ℝ) (x : ℝ) :=
  let l := Real.smoothTransition (x/(p-r))
  let u := Real.smoothTransition ((x-(p+r))/(V-(p+r)))
  1 - l*(1 - (c-s*(x-p))*(1-u))

theorem demand_props (V p r c s : ℝ) (hp : 0 < p) (hpV : p < V)
    (hr : 0 < r) (hri : r < min p (V-p)) (hs : 0 ≤ s)
    (hc : 0 ≤ c-s*(V-p) ∧ c+s*p ≤ 1) :
    let D := smoothDemand V p r c s
    ContDiff ℝ 2 D ∧ Antitone D ∧
    (∀ x ≤ 0, D x = 1) ∧ (∀ x ≥ V, D x = 0) ∧
    (∀ x ∈ Ioo (p-r) (p+r), D x = c-s*(x-p)) := by
  intro D
  let l (x : ℝ) := Real.smoothTransition (x/(p-r))
  let u (x : ℝ) := Real.smoothTransition ((x-(p+r))/(V-(p+r)))
  let a (x : ℝ) := c-s*(x-p)
  have hl : 0 < p-r := sub_pos.mpr (lt_min_iff.mp hri).1
  have hu : 0 < V-(p+r) := by linarith [(lt_min_iff.mp hri).2]
  have before (x : ℝ) (hx : x ≤ 0) : D x = 1 := by simp [D,smoothDemand,Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hx hl.le)]
  have after (x : ℝ) (hx : V ≤ x) : D x = 0 := by
    have h1 : 1 ≤ x/(p-r) := (one_le_div hl).mpr (by linarith)
    have h2 : 1 ≤ (x-(p+r))/(V-(p+r)) := (one_le_div hu).mpr (by linarith)
    simp [D,smoothDemand,Real.smoothTransition.one_of_one_le h1,Real.smoothTransition.one_of_one_le h2]
  have monol : Monotone l := fun x y h => Real.smoothTransition.monotone (div_le_div_of_nonneg_right h hl.le)
  have monou : Monotone u := fun x y h => Real.smoothTransition.monotone (div_le_div_of_nonneg_right (by linarith : x-(p+r) ≤ y-(p+r)) hu.le)
  have inner : AntitoneOn D (Icc 0 V) := by
    intro x hx y hy hxy
    have hax : a x ≤ 1 := by dsimp [a]; nlinarith [mul_nonneg hs hx.1,hc.2]
    have hay : 0 ≤ a y := by dsimp [a]; nlinarith [mul_nonneg hs (sub_nonneg.mpr hy.2),hc.1]
    have ha : a y ≤ a x := by dsimp [a]; nlinarith [mul_nonneg hs (sub_nonneg.mpr hxy)]
    have hux : 0 ≤ 1-u x := sub_nonneg.mpr (Real.smoothTransition.le_one _)
    have hux' : 1-u x ≤ 1 := sub_le_self _ (Real.smoothTransition.nonneg _)
    have hvx : 0 ≤ 1-a x*(1-u x) := sub_nonneg.mpr ((mul_le_mul hax hux' hux zero_le_one).trans (by norm_num))
    have huxy : a y*(1-u y) ≤ a x*(1-u x) :=
      mul_le_mul ha (sub_le_sub_left (monou hxy) _) (sub_nonneg.mpr (Real.smoothTransition.le_one _)) (hay.trans ha)
    change 1-l y*(1-a y*(1-u y)) ≤ 1-l x*(1-a x*(1-u x))
    exact sub_le_sub_left (mul_le_mul (monol hxy) (sub_le_sub_left huxy _) hvx (Real.smoothTransition.nonneg _)) _
  have hV := hp.trans hpV
  have upper (x) : D x ≤ 1 := by
    rcases le_or_gt x 0 with h|h
    · rw [before _ h]
    by_cases hx : V ≤ x
    · rw [after _ hx]; norm_num
    · simpa [before 0 le_rfl] using inner (show 0 ∈ Icc 0 V from ⟨le_rfl,hV.le⟩) ⟨h.le,le_of_not_ge hx⟩ h.le
  have lower (x) : 0 ≤ D x := by
    rcases le_or_gt V x with h|h
    · rw [after _ h]
    by_cases hx : x ≤ 0
    · rw [before _ hx]; norm_num
    · simpa [after V le_rfl] using inner ⟨le_of_not_ge hx,h.le⟩ (show V ∈ Icc 0 V from ⟨hV.le,le_rfl⟩) h.le
  refine ⟨?_,?_,before,after,?_⟩
  · unfold D smoothDemand; fun_prop (disch := positivity)
  · intro x y h
    by_cases hx : x ≤ 0
    · rw [before _ hx]; exact upper y
    by_cases hy : V ≤ y
    · rw [after _ hy]; exact lower x
    exact inner ⟨le_of_not_ge hx,h.trans (le_of_not_ge hy)⟩ ⟨(le_of_not_ge hx).trans h,le_of_not_ge hy⟩ h
  · intro x hx
    have h1 := Real.smoothTransition.one_of_one_le ((one_le_div hl).mpr hx.1.le)
    have h2 := Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx.2.le) hu.le)
    simp [D,smoothDemand,h1,h2]

end SwitchbackFLD.Nonidentification
open SwitchbackFLD Filter Topology MeasureTheory Set ProbabilityTheory
namespace SwitchbackFLD.Nonidentification
structure Curve (V : ℝ) where
  D : ℝ → ℝ
  smooth : ContDiff ℝ 2 D
  anti : Antitone D
  left : ∀ x ≤ 0, D x = 1
  right : ∀ x ≥ V, D x = 0

private def clip (u : ℝ) := max 0 (min 1 u)
private def eligible {V : ℝ} (F : Curve V) (u : ℝ) := Icc 0 V ∩ {p | clip u ≤ F.D p}
private noncomputable def value {V : ℝ} (F : Curve V) (u : ℝ) := sSup (eligible F u)
private theorem value_spec {V : ℝ} (hV : 0 ≤ V) (F : Curve V) (u : ℝ) :
    value F u ∈ eligible F u := by
  apply IsClosed.csSup_mem
  · exact isClosed_Icc.inter (isClosed_le continuous_const F.smooth.continuous)
  · exact ⟨0,⟨le_rfl,hV⟩,by simp [clip,F.left 0 le_rfl]⟩
  · exact ⟨V, fun p hp => hp.1.2⟩

private theorem value_iff {V : ℝ} (hV : 0 ≤ V) (F : Curve V) (u p : ℝ) (hp : p ∈ Icc 0 V) :
    p ≤ value F u ↔ clip u ≤ F.D p := by
  constructor
  · intro h
    exact (value_spec hV F u).2.trans (F.anti h)
  · intro h
    exact le_csSup (show BddAbove (eligible F u) from ⟨V,fun p hp => hp.1.2⟩) ⟨hp,h⟩

private theorem val_meas {V : ℝ} (hV : 0 ≤ V) (F : Curve V) : Measurable (value F) := by
  apply Antitone.measurable
  intro x y h
  unfold value
  apply csSup_le (s:=eligible F y) ⟨0,⟨le_rfl,hV⟩,by simp [clip,F.left 0 le_rfl]⟩
  intro p hp
  apply (value_iff hV F x p hp.1).mpr
  exact le_trans (max_le_max_left 0 (min_le_min_left 1 h)) hp.2

private noncomputable def buyers {V : ℝ} (F : Curve V) (γ : ℝ) (q : Icc (0:ℝ) 1) : Population where
  Ω := ℕ × ℝ
  μ := Measure.count.prod (volume.restrict (Ioc (0:ℝ) 1))
  arr := fun x => x.1+1
  val := fun x => value F x.2
  pat := fun _ => γ
  post := fun _ _ S _ _ => iidPost S q

private theorem cohort {V : ℝ} (F : Curve V) (γ : ℝ) (q : Icc (0:ℝ) 1) (s : Set ℝ) (t : ℕ) (ht : 1 ≤ t) :
    (buyers F γ q).μ {ω | (buyers F γ q).arr ω = t ∧ ω.2 ∈ s} = (volume.restrict (Ioc (0:ℝ) 1)) s := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  change (Measure.count.prod _ : Measure (ℕ × ℝ)) ({ω | ω.1+1 = n+1 ∧ ω.2 ∈ s}) = _
  rw [show {ω : ℕ × ℝ | ω.1+1 = n+1 ∧ ω.2 ∈ s} = ({n} : Set ℕ) ×ˢ s by ext; simp]
  simp [Measure.prod_prod]

private theorem isModel {V : ℝ} (hV : 0 ≤ V) (F : Curve V) (γ : ℝ) (hg : γ ∈ Icc 0 1)
    (q : Icc (0:ℝ) 1) : IsModel V (buyers F γ q) := by
  refine ⟨measurable_fst.add_const _,(val_meas hV F).comp measurable_snd,measurable_const,?_,fun ω => Nat.succ_le_succ (Nat.zero_le _),?_,fun ω => (value_spec hV F ω.2).1,fun _ => hg⟩
  · intro _ _ _ _ _ _ _ _; exact measurable_const
  · intro t ht
    simpa using cohort F γ q univ t ht

private theorem static {V : ℝ} (hV : 0 ≤ V) (F : Curve V) (γ : ℝ) (q : Icc (0:ℝ) 1) (t : ℕ) (ht : 1 ≤ t) (p : ℝ) :
    staticDemand (buyers F γ q) t p = F.D p := by
  let s := {u | p ≤ value F u}
  change ((buyers F γ q).μ {ω | (buyers F γ q).arr ω = t ∧ ω.2 ∈ s}).toReal = _
  rw [cohort F γ q s t ht, Measure.restrict_apply (measurableSet_le measurable_const (val_meas hV F))]
  change (volume (s ∩ Ioc 0 1)).toReal = _
  rcases le_or_gt p 0 with hp|hp
  · have heq : s ∩ Ioc 0 1 = Ioc 0 1 := inter_eq_right.mpr (fun u _ => hp.trans (value_spec hV F u).1.1)
    simp [heq,F.left p hp]
  rcases le_or_gt p V with hp'|hp'
  · have hb : F.D p ∈ Icc 0 1 := ⟨by simpa [F.right V le_rfl] using F.anti hp',
      by simpa [F.left 0 le_rfl] using F.anti hp.le⟩
    have heq : s ∩ Ioc 0 1 = Ioc 0 (F.D p) := by
      ext u
      constructor
      · rintro ⟨hu,hu'⟩
        have hh := (value_iff hV F u p ⟨hp.le,hp'⟩).mp hu
        exact ⟨hu'.1,by simpa [clip,min_eq_right hu'.2,max_eq_right hu'.1.le] using hh⟩
      · intro hu
        have hu' := hu.2.trans hb.2
        exact ⟨(value_iff hV F u p ⟨hp.le,hp'⟩).mpr (by simpa [clip,min_eq_right hu',max_eq_right hu.1.le] using hu.2),hu.1,hu'⟩
    simp [heq,hb.1]
  · have heq : s = ∅ := eq_empty_iff_forall_notMem.mpr fun u hu => hp'.not_ge (le_trans hu (value_spec hV F u).1.2)
    simp [heq,F.right p hp'.le]

private theorem constant_cesaro (f : ℕ → ℝ) (c : ℝ) (hf : ∀ t, 1 ≤ t → f t = c) :
    Tendsto (cesaro f) atTop (𝓝 c) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop 1] with T hT
  unfold cesaro
  rw [Finset.sum_congr rfl (g:=fun _ => c) (fun t ht => hf t (Finset.mem_Icc.mp ht).1)]
  have hp : 0 < (T:ℝ) := by exact_mod_cast hT
  simp [hp.ne']

private theorem average {V : ℝ} (hV : 0 ≤ V) (F : Curve V) (γ : ℝ) (q : Icc (0:ℝ) 1) :
    avgDemand (buyers F γ q) = F.D := by
  funext p
  exact (constant_cesaro _ _ fun t ht => static hV F γ q t ht p).limUnder_eq

private theorem stat_buy {V : ℝ} (hV : 0 ≤ V) (F : Curve V) {γ : ℝ} (hg : 0 ≤ γ ∧ γ < 1)
    (q : Icc (0:ℝ) 1) (hq : 0 < (q:ℝ) ∧ (q:ℝ) < 1) (S : Fin 2 → ℝ) (hS : ∀ i, 0 ≤ S i)
    (d : ℝ) (hd : d ∈ Icc 0 1) (j : ℕ → Fin 2) (t : ℕ) (ω : (buyers F γ q).Ω) :
    BuysAt S (twoQ q) d (buyers F γ q) j ω t ↔ 1 ≤ t ∧
      S (j (t-1)) + optionValue S (twoQ q) γ (S (j (t-1))) ≤ (buyers F γ q).val ω := by
  cases t with
  | zero => simp [BuysAt]
  | succ t =>
    have h := iid_rule S hS q hq d (value F ω.2) γ hd (value_spec hV F ω.2).1.1 hg.1 hg.2 (pathHist S j (t+1))
    simpa [BuysAt,buyers,pathHist,Real.coe_toNNReal _ (hS _)] using h

private theorem inClass {V Γ p r d0 ρ H γ c s : ℝ} (hV : 0 ≤ V) (F : Curve V)
    (hr : 0<r) (hs : 0 ≤ s ∧ s < d0) (hρ : 0 < ρ) (hH : 1 ≤ H)
    (hg : 0 ≤ γ ∧ γ < Γ) (hΓ : Γ < 1) (q : Icc (0:ℝ) 1) (hq : 0 < (q:ℝ) ∧ (q:ℝ)<1)
    (aff : ∀ x ∈ Ioo (p-r) (p+r), F.D x = c-s*(x-p)) :
    InClass (twoS p) (twoQ q) V Γ d0 ρ r H p (buyers F γ q) ∧
    demandGradient (buyers F γ q) p = -s := by
  let P := buyers F γ q
  have hd := F.smooth.differentiable (by norm_num)
  have hd' : ContDiff ℝ 1 (deriv F.D) := F.smooth.deriv'
  have diff' := hd'.differentiable (by norm_num)
  have hp : p ∈ Ioo (p-r) (p+r) := ⟨by linarith,by linarith⟩
  have dav (x) (hx : x ∈ Ioo (p-r) (p+r)) : deriv F.D x = -s := by
    have hh : F.D =ᶠ[𝓝 x] fun y => c-s*(y-p) := by filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy using aff y hy
    rw [hh.deriv_eq]
    simpa using (((hasDerivAt_id x).sub_const p).const_mul s |>.const_sub c).deriv
  have dav' (x) (hx : x ∈ Ioo (p-r) (p+r)) : deriv (deriv F.D) x = 0 := by
    have hh : deriv F.D =ᶠ[𝓝 x] fun _ => -s := by filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy using dav y hy
    simp [hh.deriv_eq]
  have dhp : |deriv F.D p| < d0 := by simpa [dav p hp,abs_of_nonneg hs.1] using hs.2
  have hmodel := isModel hV F γ ⟨hg.1,(hg.2.trans hΓ).le⟩ q
  have hav : avgDemand P = F.D := average hV F γ q
  refine ⟨⟨hmodel,⟨hΓ,fun _ => hg.2⟩,?_,?_,?_,?_⟩,?_⟩
  · exact ⟨fun x => ⟨F.D x, constant_cesaro _ _ fun t ht => static hV F γ q t ht x⟩,
      hav ▸ hd,hav ▸ diff'⟩
  · unfold Assumption3
    rw [hav]
    exact ⟨dhp,fun x hx => by rw [dav' x (by rw [abs_lt] at hx; constructor <;> linarith)]; simpa using hρ⟩
  · refine ⟨by linarith,hs.1.trans_lt hs.2,hρ,hr, Measure.dirac γ,fun _ _ => 1,fun _ _ => F.D, {γ},
      inferInstance,?_,?_,?_,?_,?_,?_,?_⟩
    · simp [hg.1,hg.2.le]
    · simpa using And.intro hg.1 hg.2.le
    · simp
    · intro t ht
      refine ⟨measurable_const,fun A hA => ?_⟩
      by_cases ha : γ ∈ A
      · have eq : {ω : P.Ω | P.arr ω = t ∧ P.pat ω ∈ A} = {ω | P.arr ω = t} := by
          ext ω
          change (_ ∧ γ ∈ A) ↔ _
          simp [ha]
        rw [eq,hmodel.2.2.2.2.2.1 t ht]
        simp [measureReal_def,Measure.dirac_apply' _ hA,ha]
      · have eq : {ω : P.Ω | P.arr ω = t ∧ P.pat ω ∈ A} = ∅ :=
          eq_empty_iff_forall_notMem.mpr fun _ h => ha h.2
        rw [eq,measure_empty]
        simp [measureReal_def,Measure.dirac_apply' _ hA,ha]
    · intro t ht x
      refine ⟨measurable_const,fun _ => ?_,fun A hA => ?_⟩
      · have hle : F.D x ≤ 1 := by
          rcases le_or_gt x 0 with h|h
          · rw [F.left _ h]
          · simpa [F.left 0 le_rfl] using F.anti h.le
        have hge : 0 ≤ F.D x := by
          rcases le_or_gt V x with h|h
          · rw [F.right _ h]
          · simpa [F.right V le_rfl] using F.anti h.le
        exact ⟨hge,hle⟩
      · by_cases ha : γ ∈ A
        · have hstatic := static hV F γ q t ht x
          simpa [buyers,ha,measureReal_def,Measure.dirac_apply' _ hA,hA,staticDemand] using hstatic
        · have eq : {ω : P.Ω | P.arr ω = t ∧ P.pat ω ∈ A ∧ x ≤ P.val ω} = ∅ :=
            eq_empty_iff_forall_notMem.mpr fun _ h => ha h.2.1
          rw [eq,measure_empty]
          simp [measureReal_def,Measure.dirac_apply' _ hA,ha]
    · intro g h t ht
      exact ⟨zero_le_one,hH,hd.differentiableOn,diff'.differentiableOn,dhp.le,fun x hx => by simp [dav' x hx,hρ.le]⟩
    · have mean (x : ℝ) : limUnder atTop (cesaro fun _ : ℕ => F.D x * 1) = F.D x :=
        (constant_cesaro _ _ fun _ _ => mul_one _).limUnder_eq
      have eq : (fun x => limUnder atTop (cesaro fun _ : ℕ => F.D x * 1)) = F.D := funext mean
      intro _ _
      refine ⟨fun x => ⟨F.D x,constant_cesaro _ _ fun _ _ => mul_one _⟩,?_,?_,?_⟩
      · rw [eq]; exact hd
      · rw [eq]; exact diff'
      · intro x hx; rw [eq]; exact constant_cesaro _ _ fun _ _ => mul_one _
  · intro e d he hS hd0 hd1 ι t
    have hb (u) : MeasurableSet {ω | BuysAt (twoS p e) (twoQ q) d P ι ω u} := by
      have eq : {ω : P.Ω | BuysAt (twoS p e) (twoQ q) d P ι ω u} = {ω | 1 ≤ u ∧ _ ≤ P.val ω} := Set.ext (fun ω => stat_buy hV F ⟨hg.1,hg.2.trans hΓ⟩ q hq _ hS d ⟨hd0.le,hd1.le⟩ ι u ω)
      rw [eq]
      exact (MeasurableSet.const (1≤u)).inter (measurableSet_le measurable_const hmodel.2.1)
    constructor
    · apply (measurableSet_le hmodel.1 measurable_const).inter
      apply (hb t).inter
      change MeasurableSet {ω | ∀ τ : ℕ, P.arr ω ≤ τ → τ < t → ¬ BuysAt (twoS p e) (twoQ q) d P ι ω τ}
      rw [Set.setOf_forall]
      exact MeasurableSet.iInter fun τ => (measurableSet_le hmodel.1 measurable_const).imp ((MeasurableSet.const _).imp (hb τ).compl)
    · exact (measurableSet_eq_fun hmodel.1 measurable_const).inter (hb t)
  · unfold demandGradient
    rw [hav,dav _ hp]

end SwitchbackFLD.Nonidentification
open SwitchbackFLD.Nonidentification

theorem solution (V pstar q Γ d0 ρ ϵ0 H : ℝ) (hp : 0 < pstar ∧ pstar < V)
    (hq : 0 < q ∧ q < 1) (hΓ1 : Γ < 1) (hd0 : 0 < d0) (hρ : 0 < ρ) (hϵ0 : 0 < ϵ0)
    (hΓ0 : 0 < Γ) (hH : 1 ≤ H) (hϵ0small : ϵ0 < min pstar (V - pstar))
    : ∃ c > (0 : ℝ), ∃ r > (0 : ℝ), ∀ e : ℝ, 0 < e → e < r →
      ∃ P Q : Population, InClass (twoS pstar) (twoQ q) V Γ d0 ρ ϵ0 H pstar P ∧
        InClass (twoS pstar) (twoQ q) V Γ d0 ρ ϵ0 H pstar Q ∧
        c ≤ |demandGradient P pstar - demandGradient Q pstar| ∧
        ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ (ι : ℕ → Fin 2) (t : ℕ),
          totalSales (twoS pstar e) (twoQ q) δ P ι t = totalSales (twoS pstar e) (twoQ q) δ Q ι t ∧
          sameDaySales (twoS pstar e) (twoQ q) δ P ι t = sameDaySales (twoS pstar e) (twoQ q) δ Q ι t := by
  let Q : Icc (0:ℝ) 1 := ⟨q,hq.1.le,hq.2.le⟩
  let g := Γ/2
  let k := g/(1-g)*q
  have hg : 0<g := by dsimp [g]; positivity
  have hgΓ : g<Γ := by dsimp [g]; linarith
  have hg1 := hgΓ.trans hΓ1
  have hk : 0<k := mul_pos (div_pos hg (sub_pos.mpr hg1)) hq.1
  have hV := hp.1.trans hp.2
  let a := min (d0/2) (1/(8*(V+1)))
  let b := a/(1+k)
  have ha : 0<a := lt_min (by positivity) (by positivity)
  have hab : b<a := (div_lt_self ha (by linarith : 1<1+k))
  have hb : 0<b := div_pos ha (by linarith)
  have had : a<d0 := lt_of_le_of_lt (min_le_left ..) (by linarith)
  have hscale : a*(V+1) ≤ 1/8 := by
    have := (le_div_iff₀ (by positivity : 0<8*(V+1))).mp (show a ≤ 1/(8*(V+1)) from min_le_right ..)
    linarith
  let rad := min 1 (ϵ0/(1+k))
  refine ⟨a-b,sub_pos.mpr hab,rad,lt_min zero_lt_one (div_pos hϵ0 (by linarith)),?_⟩
  intro e he her
  have he1 : e<1 := her.trans_le (min_le_left ..)
  have hei := (lt_div_iff₀ (by linarith : 0<1+k)).mp (her.trans_le (min_le_right ..))
  let c := 1/2+(a-b)*e
  have ca : 0 ≤ 1/2-a*(V-pstar) ∧ 1/2+a*pstar ≤ 1 := by
    constructor <;> nlinarith [mul_nonneg ha.le hp.1.le, mul_nonneg ha.le (sub_nonneg.mpr hp.2.le)]
  have cb : 0 ≤ c-b*(V-pstar) ∧ c+b*pstar ≤ 1 := by
    dsimp [c]; constructor <;> nlinarith [mul_nonneg (sub_nonneg.mpr hab.le) (sub_nonneg.mpr hp.2.le),
      mul_nonneg (sub_nonneg.mpr hab.le) he.le, mul_nonneg (sub_nonneg.mpr hab.le) (sub_nonneg.mpr he1.le),
      mul_nonneg (sub_nonneg.mpr hab.le) hp.1.le,ca.1, mul_nonneg ha.le (sub_nonneg.mpr hp.2.le)]
  have h1 := demand_props V pstar ϵ0 (1/2) a hp.1 hp.2 hϵ0 hϵ0small ha.le ca
  have h2 := demand_props V pstar ϵ0 c b hp.1 hp.2 hϵ0 hϵ0small hb.le cb
  let F : Curve V := ⟨_,h1.1,h1.2.1,h1.2.2.1,h1.2.2.2.1⟩
  let G : Curve V := ⟨_,h2.1,h2.2.1,h2.2.2.1,h2.2.2.2.1⟩
  let P := buyers F 0 Q
  let R := buyers G g Q
  have hp1 := inClass hV.le F hϵ0 ⟨ha.le,had⟩ hρ hH ⟨le_rfl,hΓ0⟩ hΓ1 Q hq h1.2.2.2.2
  have hp2 := inClass hV.le G hϵ0 ⟨hb.le,hab.trans had⟩ hρ hH ⟨hg.le,hgΓ⟩ hΓ1 Q hq h2.2.2.2.2
  refine ⟨P,R,hp1.1,hp2.1,?_,?_⟩
  · rw [hp1.2,hp2.2]; exact (abs_of_nonpos (by linarith : -a - -b ≤ 0)) ▸ (by linarith)
  intro d hd hd1 j t
  let S := twoS pstar e
  have hin : pstar+k*e ∈ Ioo (pstar-ϵ0) (pstar+ϵ0) := ⟨by nlinarith [mul_pos hk he],by linarith⟩
  have hlo : pstar-e ∈ Ioo (pstar-ϵ0) (pstar+ϵ0) := ⟨by nlinarith [mul_pos hk he],by linarith⟩
  have hp0 : pstar ∈ Ioo (pstar-ϵ0) (pstar+ϵ0) := ⟨by linarith,by linarith⟩
  have room {x} (hx : x ∈ Ioo (pstar-ϵ0) (pstar+ϵ0)) : x ∈ Icc 0 V := by
    obtain ⟨hl,hr⟩ := lt_min_iff.mp hϵ0small
    constructor <;> linarith [hx.1,hx.2]
  have hS (i) : 0 ≤ S i := by fin_cases i; exact hp.1.le; exact (room hlo).1
  have bz (ω : ℕ × ℝ) (i : Fin 2) :
      (S i + optionValue S (twoQ q) 0 (S i) ≤ P.val ω) ↔
        S i + optionValue S (twoQ q) g (S i) ≤ R.val ω := by
    change (_ ≤ value F ω.2) ↔ (_ ≤ value G ω.2)
    fin_cases i
    · have eq1 : S 0 + optionValue S (twoQ q) 0 (S 0) = pstar := by simp [S,twoS,optionValue]
      have eq2 : S 0 + optionValue S (twoQ q) g (S 0) = pstar+k*e := by
        simp [S,twoS,twoQ,optionValue,Fin.sum_univ_two,k,he.le];ring
      change (S 0 + _ ≤ _) ↔ (S 0 + _ ≤ _)
      change (S 0 + optionValue S (twoQ q) 0 (S 0) ≤ value F ω.2) ↔ (S 0 + optionValue S (twoQ q) g (S 0) ≤ value G ω.2)
      rw [eq1,eq2,value_iff hV.le F _ _ (room hp0),value_iff hV.le G _ _ (room hin)]
      have heq : F.D pstar = G.D (pstar+k*e) := by
        rw [show F.D pstar = _ from h1.2.2.2.2 _ hp0,show G.D (pstar+k*e) = _ from h2.2.2.2.2 _ hin]
        dsimp [c,b]; field_simp [show 1+k ≠ 0 by linarith];ring
      rw [heq]
    · have eq0 (z : ℝ) : S 1 + optionValue S (twoQ q) z (S 1) = pstar-e := by simp [S,twoS,twoQ,Fin.sum_univ_two,optionValue,he.le]
      change (S 1 + optionValue S (twoQ q) 0 (S 1) ≤ value F ω.2) ↔ (S 1 + optionValue S (twoQ q) g (S 1) ≤ value G ω.2)
      rw [eq0,eq0,value_iff hV.le F _ _ (room hlo),value_iff hV.le G _ _ (room hlo)]
      have heq : F.D (pstar-e) = G.D (pstar-e) := by
        rw [show F.D (pstar-e) = _ from h1.2.2.2.2 _ hlo,show G.D (pstar-e) = _ from h2.2.2.2.2 _ hlo]
        dsimp [c];ring
      rw [heq]
  have buy (u : ℕ) (ω : ℕ × ℝ) : BuysAt S (twoQ q) d P j ω u ↔ BuysAt S (twoQ q) d R j ω u := by
    exact (stat_buy hV.le F ⟨le_rfl,zero_lt_one⟩ Q hq S hS d ⟨hd.le,hd1.le⟩ j u ω).trans
      ((and_congr_right fun _ => bz ω _).trans (stat_buy hV.le G ⟨hg.le,hg1⟩ Q hq S hS d ⟨hd.le,hd1.le⟩ j u ω).symm)
  have first : {ω : ℕ × ℝ | FirstBuyAt S (twoQ q) d P j ω t} = {ω | FirstBuyAt S (twoQ q) d R j ω t} := by
    ext ω
    constructor
    · rintro ⟨h,b,n⟩
      exact ⟨h,(buy t ω).mp b,fun u hu ht bu => n u hu ht ((buy u ω).mpr bu)⟩
    · rintro ⟨h,b,n⟩
      exact ⟨h,(buy t ω).mpr b,fun u hu ht bu => n u hu ht ((buy u ω).mp bu)⟩
  have same : {ω | P.arr ω=t ∧ BuysAt S (twoQ q) d P j ω t} = {ω | R.arr ω=t ∧ BuysAt S (twoQ q) d R j ω t} := by
    ext ω
    exact and_congr_right fun _ => buy _ _
  constructor
  · change (P.μ {ω | FirstBuyAt S (twoQ q) d P j ω t}).toReal = _
    exact congrArg (fun A : Set (ℕ × ℝ) => (P.μ A).toReal) first
  · change (P.μ {ω | P.arr ω=t ∧ BuysAt S (twoQ q) d P j ω t}).toReal = _
    exact congrArg (fun A : Set (ℕ × ℝ) => (P.μ A).toReal) same
