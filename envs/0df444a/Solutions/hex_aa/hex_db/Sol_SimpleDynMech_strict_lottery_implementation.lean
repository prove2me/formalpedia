-- Prove2me | solution 1 for SimpleDynMech.strict_lottery_implementation
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T22:53:18.729857+00:00
-- url     : https://prove2.me/submissions/b9df4a42-2ae2-43f0-bffb-5b43e412a186

import Definitions.hex_f3.hex_e1.Def_SimpleDynMech_LotteryTies
import Definitions.hex_fc.hex_d2.Def_SimpleDynMech_MenuShapes
import Definitions.hex_30.hex_ef.Def_SimpleDynMech_Revenue
import Theorems.hex_88.hex_1a.Thm_SimpleDynMech_lemma_1
import Definitions.hex_10.hex_5a.Def_SimpleDynMech_Mechanism
import Definitions.hex_f7.hex_66.Def_SimpleDynMech_Subdifferential

open SimpleDynMech MeasureTheory Set Filter
private abbrev D := Icc (0 : ℝ) 1

private theorem truth {m : Market} (M : Mechanism m) (hi : IsIC M)
    {t : ℕ} (ht : t < m.T) {v : ℝ} (hv : v ∈ D) :
    utility M t v = bidPayoff M t v v (utility M (t+1) v) := by
  unfold utility
  conv_lhs => rw [show m.T - t = (m.T - (t+1))+1 by omega, utilityAux]
  rw [show m.T - (m.T - (t+1) + 1) = t by omega]
  apply IsGreatest.csSup_eq
  exact ⟨⟨v,hv,rfl⟩, fun _ ⟨b,hb,e⟩ => e ▸ hi t ht v hv b hb⟩

private theorem bid_le {m : Market} (M : Mechanism m) (hi : IsIC M)
    {t : ℕ} (ht : t < m.T) {v b : ℝ} (hv : v ∈ D) (hb : b ∈ D) :
    bidPayoff M t v b (utility M (t+1) v) ≤ utility M t v := by
  rw [truth M hi ht hv]
  exact hi t ht v hv b hb

private theorem zeroU {m : Market} (M : Mechanism m) (hi : IsIC M) (hp : IsVP M) (t : ℕ) :
    utility M t 0 = 0 := by
  by_cases h : t < m.T
  · rw [truth M hi h (by simp [D] : (0:ℝ) ∈ D), bidPayoff, hp t h, zeroU M hi hp (t+1)]
    ring
  · simp [utility, Nat.sub_eq_zero_of_le (by omega : m.T ≤ t), utilityAux]
termination_by m.T - t

private noncomputable def qty {m : Market} (M : Mechanism m) (d : ℕ → ℝ) (t : ℕ) (v : ℝ) : ℝ :=
  if h : t < m.T then d t * M.r t v + (1-M.r t v) * qty M d (t+1) v else 0
termination_by m.T-t

private noncomputable abbrev Q {m : Market} (M : Mechanism m) := qty M m.δ
private noncomputable abbrev S {m : Market} (M : Mechanism m) := qty M (fun _ => 1)

private theorem qb {m : Market} (M : Mechanism m) (t : ℕ) {v : ℝ} (hv : v ∈ D) :
    S M t v ∈ D ∧ 0 ≤ Q M t v ∧ ∀ k, k ≤ t → k < m.T →
      Q M t v ≤ m.δ k * S M t v := by
  by_cases ht : t < m.T
  · obtain ⟨hs,hq,hδ⟩ := qb M (t+1) hv
    have hr := M.r_mem t ht v hv
    have h := sub_nonneg.mpr hr.2
    simp only [Q,S,qty.eq_def M _ t v,dif_pos ht,one_mul]
    refine ⟨⟨add_nonneg hr.1 (mul_nonneg h hs.1),?_⟩,add_nonneg (mul_nonneg (m.δ_pos t ht).le hr.1) (mul_nonneg h hq),?_⟩
    · nlinarith only [mul_le_mul_of_nonneg_left hs.2 h]
    · intro k hkt hk
      nlinarith only [mul_le_mul_of_nonneg_right (m.δ_antitone k t hkt ht) hr.1,
        mul_le_mul_of_nonneg_left (hδ k (by omega) hk) h]
  · simp [S,Q,qty.eq_def M _ t v,ht,D]
termination_by m.T-t

private theorem qslope {m : Market} (M : Mechanism m) (hi : IsIC M) (t : ℕ)
    {v : ℝ} (hv : v ∈ D) : Q M t v ∈ subdiffIcc (utility M t) v := by
  by_cases ht : t < m.T
  · rw [Q,qty.eq_def,dif_pos ht]
    exact (lemma_1 m M hi t ht).2.1 v hv _ (qslope M hi (t+1) hv)
  · intro w hw
    simp [Q,qty.eq_def M _ t v,ht,utility,Nat.sub_eq_zero_of_le (by omega : m.T ≤ t),utilityAux]
termination_by m.T-t

private theorem Qmono {m : Market} (M : Mechanism m) (hi : IsIC M) (t : ℕ) :
    MonotoneOn (Q M t) D := by
  intro x hx y hy hxy
  rcases hxy.eq_or_lt with rfl|h
  · rfl
  · have h₁ := qslope M hi t hx y hy
    have h₂ := qslope M hi t hy x hx
    by_contra! hn
    nlinarith only [h₁,h₂,mul_pos (sub_pos.mpr h) (sub_pos.mpr hn)]

private theorem smono (a : ℝ) (b : Bool) : Monotone (singleStep a b) := by
  intro x y h
  cases b <;> simp only [singleStep,Bool.false_eq_true,if_false,if_true] <;> split_ifs <;> linarith

private theorem srange (a : ℝ) (b : Bool) (x : ℝ) :
    singleStep a b x ∈ ({0,1} : Set ℝ) := by
  cases b <;> simp [singleStep] <;> grind

private theorem densInt {m : Market} (M : Mechanism m) (ha : IsAEMeasurableMech M)
    {t : ℕ} (ht : t < m.T) : Integrable (presentDensity M t) (m.μ.restrict D) := by
  induction t with
  | zero => exact m.f_integrable 0 ht
  | succ t ih =>
    have ht' : t < m.T := by omega
    apply (m.f_integrable _ ht).add
    apply (ih ht').mul_bdd (c := 1) (aemeasurable_const.sub (ha t ht').1).aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ := m.μ) measurableSet_Icc] with x hx
    have h := M.r_mem t ht' x hx
    change ‖1 - M.r t x‖ ≤ 1
    rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr h.2)]
    linarith [h.1]

private theorem total {m : Market} (M : Mechanism m) (ha : IsAEMeasurableMech M)
    (g V : ℕ → ℝ → ℝ)
    (hg : ∀ t < m.T, AEMeasurable (g t) (m.μ.restrict D) ∧ MapsTo (g t) D D)
    (hV : ∀ t < m.T, ∀ v ∈ D, V t v = g t v + (1 - M.r t v) * V (t+1) v)
    (hend : ∀ v ∈ D, V m.T v = 0) :
    (∑ t ∈ Finset.range m.T, ∫ v in D, g t v * presentDensity M t v ∂m.μ) =
      ∫ v in D, ∑ t ∈ Finset.range m.T, V t v * m.f t v ∂m.μ := by
  rw [← integral_finsetSum]
  · apply setIntegral_congr_fun measurableSet_Icc
    intro v hv
    have H (n : ℕ) (hn : n ≤ m.T) :
        (∑ t ∈ Finset.range n, g t v * presentDensity M t v) +
          V n v * (presentDensity M n v - m.f n v) =
        ∑ t ∈ Finset.range n, V t v * m.f t v := by
      induction n with
      | zero => simp [presentDensity]
      | succ n ih =>
        rw [Finset.sum_range_succ,Finset.sum_range_succ]
        have h := ih (by omega)
        rw [hV n (by omega) v hv] at h ⊢
        rw [presentDensity]
        linarith only [h]
    simpa [hend v hv] using H m.T le_rfl
  · intro t ht
    have ht' := Finset.mem_range.mp ht
    apply (densInt M ha ht').bdd_mul (c := 1) (hg t ht').1.aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ := m.μ) measurableSet_Icc] with v hv
    have h := (hg t ht').2 hv
    simpa [Real.norm_eq_abs,abs_of_nonneg h.1] using h.2

private theorem rev_form {m : Market} (M : Mechanism m) (ha : IsAEMeasurableMech M) (hi : IsIC M) :
    revenue M = ∫ v in D, ∑ t ∈ Finset.range m.T, (v * Q M t v - utility M t v) * m.f t v ∂m.μ := by
  apply total M ha M.p (fun t v => v * Q M t v - utility M t v)
  · exact fun t ht => ⟨(ha t ht).2,M.p_mem t ht⟩
  · intro t ht v hv
    rw [Q,qty.eq_def M _ t v,dif_pos ht,truth M hi ht hv]
    unfold bidPayoff
    ring
  · intro v hv
    simp [Q,qty.eq_def M _ m.T v,utility,utilityAux]

private theorem sold_form {m : Market} (M : Mechanism m) (ha : IsAEMeasurableMech M) :
    sold M = ∫ v in D, ∑ t ∈ Finset.range m.T, S M t v * m.f t v ∂m.μ := by
  apply total M ha M.r (S M)
  · exact fun t ht => ⟨(ha t ht).1,M.r_mem t ht⟩
  · intro t ht v hv
    simp [S,qty.eq_def M _ t v,ht]
  · intro v hv
    simp [S,qty.eq_def M _ m.T v]

private noncomputable abbrev W {m : Market} (M : Mechanism m) (t : ℕ) (v : ℝ) :=
  m.δ t*v-utility M (t+1) v

private noncomputable abbrev val {m : Market} (M : Mechanism m) (t : ℕ) (v b : ℝ) :=
  W M t v * M.r t b - M.p t b

private theorem localIC {m : Market} {M : Mechanism m} (hi : IsIC M) {t} (ht : t < m.T)
    {v b : ℝ} (hv : v∈D) (hb : b∈D) : val M t v b ≤ val M t v v := by
  have h := hi t ht v hv b hb
  dsimp [bidPayoff,val,W] at *
  linarith only [h]

private theorem samePay {m : Market} {M : Mechanism m} (hi : IsIC M) {t} (ht : t < m.T)
    {v b : ℝ} (hv : v∈D) (hb : b∈D) (h : M.r t v = M.r t b) : M.p t v = M.p t b := by
  have h₁ := localIC hi ht hv hb
  have h₂ := localIC hi ht hb hv
  simp only [val,h] at h₁ h₂
  linarith

private theorem wbound {m : Market} {M : Mechanism m} (hi : IsIC M) (hp : IsVP M) {t}
    (ht : t < m.T) {v : ℝ} (hv : v∈D) : W M t v ∈ D := by
  have hz : (0:ℝ)∈D := by simp [D]
  have h₁ := qslope M hi (t+1) hz v hv
  have h₂ := qslope M hi (t+1) hv 0 hz
  rw [zeroU M hi hp] at h₁ h₂
  obtain ⟨hs,_,hb⟩ := qb M (t+1) hv
  have hδ := (hb t (by omega) ht).trans (by nlinarith only [mul_le_mul_of_nonneg_left hs.2 (m.δ_pos t ht).le] : _ ≤ m.δ t)
  constructor <;> dsimp [W] <;> nlinarith only [h₁,h₂,mul_nonneg (qb M (t+1) hz).2.1 hv.1,
    mul_le_mul_of_nonneg_right hδ hv.1,mul_le_mul_of_nonneg_right (m.δ_le_one t ht) hv.1,hv.2]

private theorem middleUnique {f : ℝ → ℝ} (hc : CutMixture 2 f)
    {x y : ℝ} (hx : x∈D) (hy : y∈D) (hxy : x ≤ y)
    (h₁ : f x ∈ Ioo 0 1) (h₂ : f y ∈ Ioo 0 1) : f x = f y := by
  obtain ⟨a,b,w,_,_,hs,he⟩ := hc
  have ex := he x hx
  have ey := he y hy
  simp only [Fin.sum_univ_two] at ex ey hs
  have m0 := smono (a 0) (b 0) hxy
  have m1 := smono (a 1) (b 1) hxy
  rcases srange (a 0) (b 0) x with h|h <;> rcases srange (a 1) (b 1) x with j|j <;>
    rcases srange (a 0) (b 0) y with k|k <;> rcases srange (a 1) (b 1) y with l|l <;>
    simp_all [mem_singleton_iff,mem_Ioo] <;> linarith

private theorem cutMono {f : ℝ → ℝ} {k} (hc : CutMixture k f) : MonotoneOn f D := by
  obtain ⟨a,b,w,_,hw,_,he⟩ := hc
  intro x hx y hy hxy
  rw [he x hx,he y hy]
  exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (smono _ _ hxy) (hw i))

private theorem flatTail {m : Market} {M : Mechanism m} (hi : IsIC M) {t} (ht : t < m.T)
    {x y z : ℝ} (hx : x∈D) (hy : y∈D) (hz : z∈D) (hxy : x<y) (hyz : y≤z)
    (he : W M t x = W M t y) :
    W M t z = W M t y ∧ Q M (t+1) z = m.δ t ∧ S M (t+1) z = 1 := by
  have hbound u (hu : u ∈ D) : Q M (t+1) u ≤ m.δ t := by
    obtain ⟨hs,_,h⟩ := qb M (t+1) hu
    exact (h t (by omega) ht).trans (by nlinarith only [mul_le_mul_of_nonneg_left hs.2 (m.δ_pos t ht).le])
  have h₁ := qslope M hi (t+1) hy x hx
  have he₁ : Q M (t+1) y = m.δ t := by
    apply le_antisymm (hbound y hy)
    by_contra! h
    dsimp [W] at he
    nlinarith only [he,h₁,mul_pos (sub_pos.mpr hxy) (sub_pos.mpr h)]
  have he₂ := le_antisymm (hbound z hz) (he₁ ▸ Qmono M hi (t+1) hy hz hyz)
  have h₂ := qslope M hi (t+1) hy z hz
  have h₃ := qslope M hi (t+1) hz y hy
  rw [he₁] at h₂
  rw [he₂] at h₃
  refine ⟨by dsimp [W];linarith only [h₂,h₃],he₂,?_⟩
  obtain ⟨hs,_,hb⟩ := qb M (t+1) hz
  have h := hb t (by omega) ht
  rw [he₂] at h
  apply le_antisymm hs.2
  by_contra! hn
  nlinarith only [h,mul_pos (m.δ_pos t ht) (sub_pos.mpr hn)]

private structure Slice {m : Market} (M : Mechanism m) (t : ℕ) where
  bid : ℝ → ℝ
  mem : MapsTo bid D D
  mono : MonotoneOn (fun v => M.r t (bid v)) D
  truthful : ∀ v∈D, val M t v (bid v) = val M t v v
  service : ∀ v∈D, M.r t (bid v) = M.r t v ∨
    Q M (t+1) v = m.δ t ∧ S M (t+1) v = 1
  ph : ℝ
  pl : ℝ
  ρ : ℝ
  strict : pl < ph
  prob : ρ ∈ D
  options : ∀ v∈D, ((M.r t (bid v) = 0 ∧ M.p t (bid v) = 0) ∨
    (M.r t (bid v) = ρ ∧ M.p t (bid v) = ρ*pl) ∨ (M.r t (bid v) = 1 ∧ M.p t (bid v) = ph))
  best : ∀ v∈D, 0 ≤ val M t v v ∧ W M t v*ρ-ρ*pl ≤ val M t v v ∧ W M t v-ph ≤ val M t v v

private theorem sliceExists {m : Market} {M : Mechanism m} (hi : IsIC M) (hp : IsVP M)
    {t} (ht : t < m.T) (hc : CutMixture 2 (M.r t)) (hL : HasLotteryInterval (M.r t)) :
    Nonempty (Slice M t) := by
  classical
  have hz : (0:ℝ)∈D := by simp [D]
  have wait v (hv : v∈D) : 0 ≤ val M t v v := by
    have h := localIC hi ht hv hz
    unfold val at h ⊢
    rw [hp t ht] at h
    linarith only [h,mul_nonneg (wbound hi hp ht hv).1 (M.r_mem t ht 0 hz).1]
  have zp v (hv : v∈D) (h : M.r t v = 0) : M.p t v = 0 := by
    have hh := wait v hv
    simp [val,h] at hh
    linarith [(M.p_mem t ht v hv).1]
  have hm := cutMono hc
  by_cases mid : ∃ y∈D, M.r t y ∈ Ioo 0 1
  · obtain ⟨y,hy,hρ⟩ := mid
    let ρ := M.r t y
    let pl := M.p t y / ρ
    have hpay : M.p t y = ρ*pl := by dsimp [pl,ρ];field_simp [ne_of_gt hρ.1]
    have midEq v (hv : v∈D) (h : M.r t v ∈ Ioo 0 1) : M.r t v = ρ ∧ M.p t v = ρ*pl := by
      have he : M.r t v = ρ := (le_total v y).elim (fun h' => middleUnique hc hv hy h' h hρ)
        (fun h' => (middleUnique hc hy hv h' hρ h).symm)
      exact ⟨he,(samePay hi ht hv hy he).trans hpay⟩
    have low v (hv : v∈D) : W M t v*ρ-ρ*pl ≤ val M t v v := by
      simpa only [val,hpay,ρ] using localIC hi ht hv hy
    have casesR v (hv : v∈D) : M.r t v=0 ∨ M.r t v∈Ioo 0 1 ∨ M.r t v=1 := by
      obtain ⟨ha,hb⟩ := M.r_mem t ht v hv
      rcases ha.eq_or_lt with h|h
      · exact Or.inl h.symm
      rcases hb.eq_or_lt with h'|h'
      · exact Or.inr (Or.inr h')
      · exact Or.inr (Or.inl ⟨h,h'⟩)
    let big := max 2 (pl+1)
    have hbig : pl < big := lt_of_lt_of_le (by linarith : pl<pl+1) (le_max_right ..)
    have unused v (hv : v∈D) : W M t v-big ≤ val M t v v := by
      linarith only [(wbound hi hp ht hv).2,le_max_left (2:ℝ) (pl+1),wait v hv]
    by_cases full : ∃ z∈D, M.r t z = 1
    · obtain ⟨z,hz',hfull⟩ := full
      let ph := M.p t z
      have high v (hv : v∈D) : W M t v-ph ≤ val M t v v := by
        simpa only [val,hfull,mul_one,ph] using localIC hi ht hv hz'
      have limits v (hv : v∈D) (h : M.r t v∈Ioo 0 1) :
          pl ≤ W M t v ∧ W M t v - ph ≤ ρ*(W M t v-pl) := by
        obtain ⟨hr,hp'⟩ := midEq v hv h
        have a := wait v hv
        have b := high v hv
        simp only [val,hr,hp'] at a b
        constructor
        · by_contra! hn
          nlinarith only [a,mul_pos hρ.1 (sub_pos.mpr hn)]
        · linarith only [b]
      have order := limits y hy hρ
      have hle : pl ≤ ph := by
        nlinarith only [order.2,mul_nonneg (sub_nonneg.mpr hρ.2.le) (sub_nonneg.mpr order.1)]
      rcases hle.lt_or_eq with hlt|he
      · refine ⟨⟨id,fun _ h=>h,hm,fun _ _=>rfl,fun _ _=>Or.inl rfl,ph,pl,ρ,hlt,
          ⟨hρ.1.le,hρ.2.le⟩,?_,fun v hv=>⟨wait v hv,low v hv,high v hv⟩⟩⟩
        intro v hv
        rcases casesR v hv with h|h|h
        · exact Or.inl ⟨h,zp v hv h⟩
        · exact Or.inr (Or.inl (midEq v hv h))
        · exact Or.inr (Or.inr ⟨h,samePay hi ht hv hz' (h.trans hfull.symm)⟩)
      · have flat v (hv : v∈D) (h : M.r t v∈Ioo 0 1) : W M t v = pl := by
          have hl := limits v hv h
          apply le_antisymm _ hl.1
          by_contra! hn
          nlinarith only [hl.2,he,mul_pos (sub_pos.mpr hρ.2) (sub_pos.mpr hn)]
        obtain ⟨a,ha,b,hb,hab,hpa,hpb⟩ := hL ⟨y,hy,hρ⟩ ⟨z,hz',hfull⟩
        have tail v (hv : v∈D) (h : M.r t v=1) :
            W M t v = pl ∧ Q M (t+1) v=m.δ t ∧ S M (t+1) v=1 := by
          have hbv : b≤v := by
            by_contra! hn
            have := hm hv hb hn.le
            linarith only [this,h,hpb.2]
          have H := flatTail hi ht ha hb hv hab hbv ((flat a ha hpa).trans (flat b hb hpb).symm)
          exact ⟨H.1.trans (flat b hb hpb),H.2⟩
        let bid v := if M.r t v=1 then y else v
        have clip v (hv : v∈D) : M.r t (bid v) = min (M.r t v) ρ := by
          rcases casesR v hv with h|h|h
          · simp [bid,h,show 0 ≤ ρ from hρ.1.le]
          · have hh := (midEq v hv h).1
            simp only [bid,if_neg h.2.ne,hh,min_self]
          · simp [bid,h,min_eq_right hρ.2.le,ρ]
        refine ⟨⟨bid,?_,?_,?_,?_,big,pl,ρ,hbig,⟨hρ.1.le,hρ.2.le⟩,?_,fun v hv=>⟨wait v hv,low v hv,unused v hv⟩⟩⟩
        · intro v hv; by_cases h : M.r t v=1 <;> simp [bid,h,hy,hv]
        · intro v hv u hu hvu
          change M.r t (bid v) ≤ M.r t (bid u)
          rw [clip v hv,clip u hu]
          exact min_le_min (hm hv hu hvu) le_rfl
        · intro v hv
          by_cases h : M.r t v=1
          · have hf := samePay hi ht hv hz' (h.trans hfull.symm)
            change M.p t v=ph at hf
            simp only [bid,h,if_true,val,hpay,hf,(tail v hv h).1,mul_one,← he]
            change pl*ρ-ρ*pl=pl-pl
            ring
          · simp [bid,h]
        · intro v hv
          by_cases h : M.r t v=1
          · exact Or.inr (tail v hv h).2
          · exact Or.inl (by simp [bid,h])
        · intro v hv
          rcases casesR v hv with h|h|h
          · exact Or.inl (by simpa [bid,h] using And.intro h (zp v hv h))
          · exact Or.inr (Or.inl (by simpa [bid,h.2.ne] using midEq v hv h))
          · exact Or.inr (Or.inl (by simp only [bid,h,if_true];exact ⟨rfl,hpay⟩))
    · refine ⟨⟨id,fun _ h=>h,hm,fun _ _=>rfl,fun _ _=>Or.inl rfl,big,pl,ρ,hbig,
        ⟨hρ.1.le,hρ.2.le⟩,?_,fun v hv=>⟨wait v hv,low v hv,unused v hv⟩⟩⟩
      intro v hv
      rcases casesR v hv with h|h|h
      · exact Or.inl ⟨h,zp v hv h⟩
      · exact Or.inr (Or.inl (midEq v hv h))
      · exact False.elim (full ⟨v,hv,h⟩)
  · have bin v (hv : v∈D) : M.r t v=0 ∨ M.r t v=1 := by
      have h := M.r_mem t ht v hv
      by_contra! hn
      exact mid ⟨v,hv,lt_of_le_of_ne h.1 (Ne.symm hn.1),lt_of_le_of_ne h.2 hn.2⟩
    obtain ⟨ph,hph,hall,hbest⟩ : ∃ ph : ℝ, 0≤ph ∧ (∀ v∈D, M.r t v=1 → M.p t v=ph) ∧
        ∀ v∈D, W M t v-ph ≤ val M t v v := by
      by_cases full : ∃ z∈D, M.r t z=1
      · obtain ⟨z,hz',h⟩ := full
        exact ⟨M.p t z,(M.p_mem t ht z hz').1,fun v hv he=>samePay hi ht hv hz' (he.trans h.symm),
          fun v hv=>by simpa only [val,h,mul_one] using localIC hi ht hv hz'⟩
      · exact ⟨1,zero_le_one,fun v hv he=>False.elim (full ⟨v,hv,he⟩),
          fun v hv=>by linarith only [(wbound hi hp ht hv).2,wait v hv]⟩
    refine ⟨⟨id,fun _ h=>h,hm,fun _ _=>rfl,fun _ _=>Or.inl rfl,ph,-1,0,by linarith,hz,?_,?_⟩⟩
    · intro v hv
      rcases bin v hv with h|h
      · exact Or.inl ⟨h,zp v hv h⟩
      · exact Or.inr (Or.inr ⟨h,hall v hv h⟩)
    · intro v hv
      simpa using And.intro (wait v hv) (And.intro (wait v hv) (hbest v hv))

theorem solution (m : Market) (M : Mechanism m) (hF : IsFeasible M)
    (hc : ∀ t < m.T, CutMixture 2 (M.r t)) (hl : ∀ t < m.T, HasLotteryInterval (M.r t)) :
    ∃ N : Mechanism m, IsFeasible N ∧ revenue N = revenue M ∧ IsPriceLotteryMech N := by
  classical
  obtain ⟨ha,hi,hp,hstock⟩ := hF
  let sl (t : ℕ) (ht : t < m.T) := Classical.choice (sliceExists hi hp ht (hc t ht) (hl t ht))
  let b (t : ℕ) := if ht : t < m.T then (sl t ht).bid else id
  have bh t (ht : t < m.T) : b t = (sl t ht).bid := dif_pos ht
  have bmem t (ht : t < m.T) : MapsTo (b t) D D := bh t ht ▸ (sl t ht).mem
  let N : Mechanism m := ⟨fun t v => M.r t (b t v),fun t v => M.p t (b t v),
    fun t ht v hv => M.r_mem t ht _ (bmem t ht hv),fun t ht v hv => M.p_mem t ht _ (bmem t ht hv)⟩
  have htruth t (ht : t < m.T) v (hv : v ∈ D) :
      bidPayoff N t v v (utility M (t+1) v) = utility M t v := by
    have h := (sl t ht).truthful v hv
    rw [← bh t ht] at h
    rw [truth M hi ht hv]
    dsimp [N,bidPayoff,val,W] at *
    linarith only [h]
  have hbid t (ht : t < m.T) v (hv : v∈D) x (hx : x∈D) :
      bidPayoff N t v x (utility M (t+1) v) ≤ utility M t v :=
    bid_le M hi ht hv (bmem t ht hx)
  have hU t v (hv : v ∈ D) : utility N t v = utility M t v := by
    induction h : m.T-t using Nat.strong_induction_on generalizing t with
    | h n ih =>
      by_cases ht : t < m.T
      · conv_lhs =>
          unfold utility
          rw [show m.T-t = (m.T-(t+1))+1 by omega, utilityAux, show m.T-(m.T-(t+1)+1) = t by omega]
        change sSup ((fun x => bidPayoff N t v x (utility N (t+1) v)) '' D) = _
        rw [ih (m.T-(t+1)) (by omega) (t+1) rfl]
        apply IsGreatest.csSup_eq
        exact ⟨⟨v,hv,htruth t ht v hv⟩,fun _ ⟨x,hx,e⟩ => e ▸ hbid t ht v hv x hx⟩
      · simp [utility,Nat.sub_eq_zero_of_le (by omega : m.T ≤ t),utilityAux]
  have hic : IsIC N := by
    intro t ht v hv x hx
    rw [hU _ v hv,htruth t ht v hv]
    exact hbid t ht v hv x hx
  have hvp : IsVP N := by
    intro t ht
    have h := htruth t ht 0 (by simp [D])
    simp only [bidPayoff,zeroU M hi hp,mul_zero,zero_mul,add_zero,zero_sub,neg_eq_zero] at h
    exact h
  have hmeas : IsAEMeasurableMech N := by
    intro t ht
    have hm : MonotoneOn (N.r t) D := by
      change MonotoneOn (fun v => M.r t (b t v)) D
      rw [bh t ht];exact (sl t ht).mono
    refine ⟨aemeasurable_restrict_of_monotoneOn measurableSet_Icc hm,
      aemeasurable_restrict_of_monotoneOn measurableSet_Icc ?_⟩
    intro x hx y hy hxy
    have h := hic t ht x hx y hy
    rw [hU _ x hx] at h
    have hpos := (wbound hi hp ht hx).1
    dsimp only [bidPayoff,W] at h hpos
    nlinarith only [h,mul_nonneg (sub_nonneg.mpr (hm hx hy hxy)) hpos]
  have hqty t v (hv : v∈D) : Q N t v = Q M t v ∧ S N t v = S M t v := by
    induction h : m.T-t using Nat.strong_induction_on generalizing t with
    | h n ih =>
      by_cases ht : t < m.T
      · obtain ⟨hQ,hS⟩ := ih (m.T-(t+1)) (by omega) (t+1) rfl
        simp only [Q,S,qty.eq_def _ _ t v,dif_pos ht]
        change _ + _*Q N (t+1) v = _ + _*Q M (t+1) v ∧ _ + _*S N (t+1) v = _ + _*S M (t+1) v
        rw [hQ,hS]
        rcases (sl t ht).service v hv with he|⟨hq,hs⟩
        · have e : N.r t v = M.r t v := by change M.r t (b t v) = _;rw [bh t ht];exact he
          rw [e]
          exact ⟨rfl,rfl⟩
        · rw [hq,hs];constructor <;> ring
      · simp [Q,S,qty.eq_def _ _ t v,ht]
  have hS : sold N = sold M := by
    rw [sold_form N hmeas,sold_form M ha]
    apply setIntegral_congr_fun measurableSet_Icc
    intro v hv
    exact Finset.sum_congr rfl (fun t _ => by rw [(hqty t v hv).2])
  have hR : revenue N = revenue M := by
    rw [rev_form N hmeas hic,rev_form M ha hi]
    apply setIntegral_congr_fun measurableSet_Icc
    intro v hv
    exact Finset.sum_congr rfl (fun t _ => by rw [(hqty t v hv).1,hU t v hv])
  refine ⟨N,⟨hmeas,hic,hvp,hS.le.trans hstock⟩,hR,?_⟩
  intro t ht
  let A := sl t ht
  refine ⟨A.ph,A.pl,A.ρ,_,A.strict,A.prob,rfl,?_⟩
  intro v hv
  have he := A.truthful v hv
  obtain ⟨wait,low,high⟩ := A.best v hv
  have hr : N.r t v = M.r t (A.bid v) := by change M.r t (b t v) = _;rw [bh t ht]
  have hvp' : N.p t v = M.p t (A.bid v) := by change M.p t (b t v) = _;rw [bh t ht]
  rw [hr,hvp']
  refine ⟨A.options v hv,?_⟩
  simp only [menuPayoff,hU _ v hv]
  dsimp only [val,W] at he wait low high
  constructor
  · linarith only [he,wait]
  constructor <;> linarith only [he,low,high]
