-- Prove2me | solution 1 for ConformalOutlierTesting.storey_bh_prds_bound
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-29T00:37:06.286253+00:00
-- url     : https://prove2.me/submissions/52c900bf-efe7-4e15-8592-dfa50f3b052b

import Mathlib
import Definitions.hex_a3.hex_97.Def_ConformalOutlierTesting_Basic

section
open Set ConformalOutlierTesting
open scoped Classical

namespace AetherStorey
theorem order_filter {m : ℕ} (p : Fin m → ℝ) (k : Fin m) (D : ℝ → Prop)
    (hD : ∀ x y, x ≤ y → D y → D x) :
    D (orderStat p k) ↔ k.val < (Finset.univ.filter fun j => D (p j)).card := by
  classical
  have eq : (Finset.univ.filter fun j => D (orderStat p j)).map (Tuple.sort p).toEmbedding =
      Finset.univ.filter fun j => D (p j) := by
    ext i
    constructor
    · intro h
      obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp h
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
    · intro h
      refine Finset.mem_map.mpr ⟨(Tuple.sort p).symm i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,
        Equiv.apply_symm_apply _ _⟩
      simpa [orderStat] using (Finset.mem_filter.mp h).2
  rw [← eq,Finset.card_map]
  apply Iff.symm
  apply Fin.lt_card_filter_univ_iff_apply_of_imp
  intro i j hij
  exact hD _ _ (Tuple.monotone_sort p hij)

theorem order_mono {m : ℕ} {p q : Fin m → ℝ} (hpq : p ≤ q) (k : Fin m) :
    orderStat p k ≤ orderStat q k := by
  let a := orderStat q k
  have leP := fun (x y : ℝ) (h : x ≤ y) (hy : y ≤ a) => h.trans hy
  apply (order_filter p k (fun x => x ≤ a) leP).2
  have lower := (order_filter q k (fun x => x ≤ a) leP).1 le_rfl
  exact lower.trans_le (Finset.card_le_card (Finset.monotone_filter_right _ fun i _ hi => (hpq i).trans hi))

theorem threshold {m : ℕ} (hm : 0 < m) (p : Fin m → ℝ) (α lam r : ℝ) (hl : lam < 1) :
    α*r/(m*storeyPi0 lam p) = α*(1-lam)*r/(1+storeyA lam p) := by
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hl' : 1-lam ≠ 0 := (sub_pos.mpr hl).ne'
  unfold storeyPi0
  field_simp
  <;> ring

theorem storey_count_antitone {m : ℕ} (hm : 0 < m) {α lam : ℝ} (hα : 0 ≤ α)
    (hl : lam < 1) : Antitone (@storeyCount m α lam) := by
  intro p q hpq
  have hA : storeyA lam p ≤ storeyA lam q :=
    Finset.card_le_card (Finset.monotone_filter_right _ fun i _ hi => hi.trans (hpq i))
  unfold storeyCount
  apply Finset.sup_mono
  apply Finset.monotone_filter_right
  intro r _ hr
  obtain ⟨hle,hlt⟩ := hr
  rw [threshold hm q _ _ _ hl] at hle
  rw [threshold hm p _ _ _ hl]
  refine ⟨(order_mono hpq _).trans (hle.trans ?_), (order_mono hpq _).trans_lt hlt⟩
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  exact_mod_cast Nat.add_le_add_left hA 1

theorem rej_card_eq_count {m : ℕ} (p : Fin m → ℝ) {α lam : ℝ} (hα : 0 ≤ α)
    (hl : lam < 1) : (storeyRej α lam p).card = storeyCount α lam p := by
  classical
  let R := storeyCount α lam p
  let th := fun (r : ℕ) => α*(r:ℝ)/(m*storeyPi0 lam p)
  have den : 0 ≤ (m:ℝ)*storeyPi0 lam p := by unfold storeyPi0; positivity
  have mono : Monotone th := fun a b hab =>
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by exact_mod_cast hab) hα) den
  let D := fun r x => x ≤ th r ∧ x < lam
  have down r : ∀ x y, x ≤ y → D r y → D r x :=
    fun x y h hy => ⟨h.trans hy.1,h.trans_lt hy.2⟩
  let valid := Finset.univ.filter fun k : Fin m => D (k.val+1) (orderStat p k)
  have sup_eq : R = valid.sup (fun k => k.val+1) := by
    unfold R storeyCount valid D th
    simp only [Nat.cast_add,Nat.cast_one]
  let A := Finset.univ.filter fun i => D R (p i)
  have ifR (k : Fin m) : D R (orderStat p k) ↔ k.val < A.card := by
    rw [order_filter p k (D R) (down R)]
    apply Iff.of_eq
    apply congrArg (fun s : Finset (Fin m) => k.val < s.card)
    ext i
    simp [A]
  change A.card = R
  apply le_antisymm
  · by_contra! h
    have hcard : A.card ≤ m := by simpa using A.card_le_univ
    let k : Fin m := ⟨A.card-1,by omega⟩
    have hk : k.val + 1 = A.card := by dsimp [k]; omega
    have kth := (ifR k).2 (by omega)
    have vk : k ∈ valid := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      kth.1.trans (mono (by omega)),kth.2⟩
    have hs := Finset.le_sup (f := fun j : Fin m => j.val+1) vk
    rw [← sup_eq,hk] at hs
    omega
  · rw [sup_eq]
    apply Finset.sup_le
    intro k hk
    have v := (Finset.mem_filter.mp hk).2
    change D (k.val+1) (orderStat p k) at v
    have small : k.val+1 ≤ R := sup_eq ▸ Finset.le_sup (f := fun j : Fin m => j.val+1) hk
    have kth : D R (orderStat p k) := ⟨v.1.trans (mono small),v.2⟩
    exact (ifR k).1 kth

end AetherStorey
end

open MeasureTheory ProbabilityTheory Filter Topology Set BoundedContinuousFunction

namespace ConformalOutlierTesting

theorem _root_.solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {m : ℕ} (p : Ω → Fin m → ℝ) (hp : Measurable p)
    (H₀ : Finset (Fin m)) (hprds : IsPRDS P p H₀)
    (hsu : ∀ i ∈ H₀, ∀ t ∈ Icc (0 : ℝ) 1, P {ω | p ω i ≤ t} ≤ ENNReal.ofReal t)
    (pmin : ℝ) (hpmin : pmin ∈ Icc (0 : ℝ) 1) (hlb : ∀ i ∈ H₀, ∀ᵐ ω ∂P, pmin ≤ p ω i)
    (α lam : ℝ) (hα : α ∈ Ioo (0 : ℝ) 1) (hlam : lam ∈ Ioo (0 : ℝ) 1)
    (hpos : ∀ i ∈ H₀, 0 < P {ω | p ω i ≤ max (α * (1 - lam) / m) pmin}) :
    fdr P (fun ω => storeyRej α lam (p ω)) H₀ ≤
      α * (1 - lam) * ∑ i ∈ H₀, ∫ ω, 1 / (1 + (storeyA lam (p ω) : ℝ))
        ∂(ProbabilityTheory.cond P {ω | p ω i ≤ max (α * (1 - lam) / m) pmin}) := by
  classical
  have antiA (x y : Fin m → ℝ) (hxy : x ≤ y) : storeyA lam x ≤ storeyA lam y := by
    apply Finset.card_le_card
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.trans (hxy i)⟩
  have zero_null (i : Fin m) (hi : i ∈ H₀) : P {ω | p ω i ≤ 0} = 0 := by
    apply le_antisymm _ bot_le
    simpa using hsu i hi 0 (by simp)
  by_cases hh : H₀ = ∅
  · simp [hh, fdr, fdp]
  let E (i : Fin m) (s : ℝ) := {ω | p ω i ≤ s}
  have upperCross (i : Fin m) (hi : i ∈ H₀) (A : Set (Fin m → ℝ))
      (hu : IsUpperSet A) (hA : MeasurableSet A) (s t : ℝ) (hst : s ≤ t) :
      (∫ ω in E i s, (p ⁻¹' A).indicator (fun _ => (1 : ℝ)) ω ∂P) * P.real (E i t) ≤
      (∫ ω in E i t, (p ⁻¹' A).indicator (fun _ => (1 : ℝ)) ω ∂P) * P.real (E i s) := by
    let X := fun ω => p ω i
    have mX : Measurable X := (measurable_pi_apply i).comp hp
    let g := (p ⁻¹' A).indicator (fun _ => (1 : ℝ))
    have ig : Integrable g P := (integrable_const _).indicator (hA.preimage hp)
    obtain ⟨f,mf,ef⟩ := hprds i hi A hu hA
    have iF : Integrable (fun ω => f (X ω)) P := integrable_condExp.congr ef.symm
    have eqI (u : ℝ) : (∫ ω in E i u, g ω ∂P) = ∫ ω in E i u, f (X ω) ∂P := by
      rw [← setIntegral_condExp mX.comap_le ig (show MeasurableSet[MeasurableSpace.comap X inferInstance] (E i u) from ⟨Iic u, measurableSet_Iic, rfl⟩)]
      exact integral_congr_ae (ae_restrict_of_ae ef.symm)
    change (∫ ω in E i s, g ω ∂P) * _ ≤ (∫ ω in E i t, g ω ∂P) * _
    rw [eqI, eqI]
    let D := E i t \ E i s
    have ms (u : ℝ) : MeasurableSet (E i u) := mX measurableSet_Iic
    have md : MeasurableSet D := (ms t).diff (ms s)
    have hd : Disjoint (E i s) D := Set.disjoint_sdiff_right
    have eu : E i s ∪ D = E i t := Set.union_sdiff_cancel (fun _ h => le_trans h hst)
    have lo := setIntegral_mono_on (μ := P) iF.integrableOn (integrable_const (f s)).integrableOn (ms s)
      (show ∀ ω ∈ E i s, f (X ω) ≤ f s from fun _ h => mf h)
    have up := setIntegral_mono_on (μ := P) (integrable_const (f s)).integrableOn iF.integrableOn md
      (show ∀ ω ∈ D, f s ≤ f (X ω) from fun _ h => mf (le_of_not_ge h.2))
    simp only [setIntegral_const, smul_eq_mul] at lo up
    rw [← eu, setIntegral_union hd md iF.integrableOn iF.integrableOn, measureReal_union hd md]
    have l := mul_le_mul_of_nonneg_right lo (measureReal_nonneg (μ := P) (s := D))
    have u := mul_le_mul_of_nonneg_right up (measureReal_nonneg (μ := P) (s := E i s))
    linarith only [show (∫ ω in E i s, f (X ω) ∂P) * P.real D ≤
      (∫ ω in D, f (X ω) ∂P) * P.real (E i s) by nlinarith only [l,u]]
  have telescope (base : ℝ) (C : ℝ → ℝ) (W : ℝ → ℝ → ℝ)
      (nonneg : ∀ b s, base ≤ s → 0 ≤ W b s)
      (decr : ∀ b s t, base ≤ s → s ≤ t → W b t ≤ W b s)
      (step : ∀ b x, b < x → base ≤ x → C x + W x x ≤ W b x)
      (T : Finset ℝ) :
      ∀ b s, base ≤ s → (∀ x ∈ T, b < x ∧ s ≤ x) → ∑ x ∈ T, C x ≤ W b s := by
    induction T using Finset.induction_on_min with
    | empty => intro b s hs _; simpa using nonneg b s hs
    | insert x T hx ih =>
      intro b s hs h
      have hb := h x (Finset.mem_insert_self x T)
      have hbase := hs.trans hb.2
      have hn : x ∉ T := fun hmem => (lt_irrefl x) (hx x hmem)
      rw [Finset.sum_insert hn]
      have ih_le := ih x x hbase (fun j hj => ⟨hx j hj, (hx j hj).le⟩)
      have st := step b x hb.1 hbase
      have dc := decr b s x hs hb.2
      linarith
  have lowerCross (i : Fin m) (hi : i ∈ H₀) (D : Set (Fin m → ℝ))
      (hd : IsLowerSet D) (md : MeasurableSet D) (s t : ℝ) (hst : s ≤ t) :
      P.real (E i t ∩ p ⁻¹' D) * P.real (E i s) ≤
        P.real (E i s ∩ p ⁻¹' D) * P.real (E i t) := by
    have h := upperCross i hi Dᶜ hd.compl md.compl s t hst
    have splitMass (u : ℝ) :
        (∫ ω in E i u, (p ⁻¹' Dᶜ).indicator (fun _ => (1 : ℝ)) ω ∂P) =
          P.real (E i u) - P.real (E i u ∩ p ⁻¹' D) := by
      rw [integral_indicator ((md.compl).preimage hp), setIntegral_const, smul_eq_mul, mul_one,
        Measure.real, Measure.restrict_apply ((md.compl).preimage hp)]
      change P.real ((p ⁻¹' D)ᶜ ∩ E i u) = _
      rw [Set.inter_comm]
      exact eq_sub_of_add_eq (measureReal_sdiff_add_inter (μ := P) (s := E i u) (md.preimage hp))
    rw [splitMass, splitMass] at h
    linarith only [h]
  let base := max (α * (1 - lam) / m) pmin
  have positiveMass (i : Fin m) (hi : i ∈ H₀) {s : ℝ} (hs : base ≤ s) :
      0 < P.real (E i s) :=
    ENNReal.toReal_pos ((hpos i hi).trans_le (measure_mono (show E i base ⊆ E i s from
      fun _ h => le_trans h hs))).ne' (measure_ne_top _ _)
  let Q (i : Fin m) (s : ℝ) (D : Set (Fin m → ℝ)) :=
    P.real (E i s ∩ p ⁻¹' D) / P.real (E i s)
  have layer (i : Fin m) (hi : i ∈ H₀) (V : (Fin m → ℝ) → ℝ)
      (mv : Measurable V) (av : Antitone V) (D : Set (Fin m → ℝ))
      (ld : IsLowerSet D) (md : MeasurableSet D) (T : Finset ℝ)
      (hT : ∀ x ∈ T, 0 < x ∧ base ≤ x) :
      ∑ x ∈ T, Q i x (D ∩ {z | V z = x}) ≤ Q i base D := by
    let tail (b : ℝ) := D ∩ {z | b < V z}
    have mt b : MeasurableSet (tail b) := md.inter (measurableSet_lt measurable_const mv)
    have ltD b : IsLowerSet (tail b) :=
      fun _ _ h hz => ⟨ld h hz.1, hz.2.trans_le (av h)⟩
    have bound := telescope base (fun x => Q i x (D ∩ {z | V z = x}))
      (fun b s => Q i s (tail b))
      (fun _ _ _ => div_nonneg measureReal_nonneg measureReal_nonneg)
      (fun b s t hs hst => (div_le_div_iff₀ (positiveMass i hi (hs.trans hst))
        (positiveMass i hi hs)).mpr (lowerCross i hi _ (ltD b) (mt b) s t hst))
      (by
        intro b x hbx _
        let eqx := E i x ∩ p ⁻¹' (D ∩ {z | V z = x})
        let gtx := E i x ∩ p ⁻¹' tail x
        have dis : Disjoint eqx gtx := Set.disjoint_left.mpr fun _ he hg =>
          (ne_of_gt hg.2.2) he.2.2
        have meas : MeasurableSet gtx :=
          (measurableSet_le ((measurable_pi_apply i).comp hp) measurable_const).inter ((mt x).preimage hp)
        have sub : eqx ∪ gtx ⊆ E i x ∩ p ⁻¹' tail b := by
          rintro w (hw | hw)
          · exact ⟨hw.1, hw.2.1, hbx.trans_eq hw.2.2.symm⟩
          · exact ⟨hw.1, hw.2.1, hbx.trans hw.2.2⟩
        change P.real eqx / _ + P.real gtx / _ ≤ _
        rw [← add_div, ← measureReal_union dis meas]
        exact div_le_div_of_nonneg_right (measureReal_mono sub) measureReal_nonneg)
      T 0 base le_rfl hT
    exact bound.trans (div_le_div_of_nonneg_right (measureReal_mono
      (Set.inter_subset_inter_right _ (Set.preimage_mono Set.inter_subset_left))) measureReal_nonneg)
  obtain ⟨i₀, _⟩ := Finset.nonempty_iff_ne_empty.mpr hh
  have hm : 0 < m := Nat.zero_le i₀.val |>.trans_lt i₀.isLt
  let A := @storeyA m lam
  let R := @storeyCount m α lam
  let c := α * (1 - lam)
  have hc : 0 < c := mul_pos hα.1 (sub_pos.mpr hlam.2)
  let V (z : Fin m → ℝ) := c * (R z : ℝ) / (1 + (A z : ℝ))
  have mcard (S : (Fin m → ℝ) → Finset (Fin m)) (hS : Measurable S) :
      Measurable (fun z => (S z).card) := (measurable_of_countable (f := Finset.card)).comp hS
  have mA : Measurable A := by
    apply mcard (fun z => Finset.univ.filter fun j => lam ≤ z j)
    apply measurable_finset_iff.mpr
    intro j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact measurableSet_setOfPred.mp (measurableSet_le measurable_const (measurable_pi_apply j))
  have mo (k : Fin m) : Measurable (fun z : Fin m → ℝ => orderStat z k) := by
    apply measurable_of_Iic
    intro t
    let S (z : Fin m → ℝ) := Finset.univ.filter fun j => z j ≤ t
    have ms : Measurable S := by
      apply measurable_finset_iff.mpr
      intro j
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      exact measurableSet_setOfPred.mp (measurableSet_le (measurable_pi_apply j) measurable_const)
    convert measurableSet_lt (measurable_const (a := k.val)) (mcard S ms) using 1
    ext z
    exact AetherStorey.order_filter z k (fun v => v ≤ t) (fun _ _ h h' => h.trans h')
  have maReal : Measurable (fun z => (A z : ℝ)) := (measurable_from_nat (f := fun k : ℕ => (k : ℝ))).comp mA
  have mR : Measurable R := by
    let S (z : Fin m → ℝ) := Finset.univ.filter fun k : Fin m =>
      orderStat z k ≤ c * ((k : ℕ) + 1 : ℝ) / (1 + (A z : ℝ)) ∧ orderStat z k < lam
    have ms : Measurable S := by
      apply measurable_finset_iff.mpr
      intro k
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      exact measurableSet_setOfPred.mp ((measurableSet_le (mo k)
        (measurable_const.div (measurable_const.add maReal))).inter
        (measurableSet_lt (mo k) measurable_const))
    convert (measurable_of_countable (f := fun s : Finset (Fin m) => s.sup (fun k => k.val+1))).comp ms using 1
    funext z
    simp [R, storeyCount, S, AetherStorey.threshold hm _ _ _ _ hlam.2, c, A, Function.comp_def]
  have mv : Measurable V := (measurable_const.mul ((measurable_from_nat (f := fun k : ℕ => (k : ℝ))).comp mR)).div
    (measurable_const.add maReal)
  have av : Antitone V := by
    intro z y h
    have hr : R y ≤ R z := AetherStorey.storey_count_antitone hm hα.1.le hlam.2 h
    have ha := antiA z y h
    dsimp only [V]
    apply le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr hr) hc.le) (by positivity))
    apply div_le_div_of_nonneg_left (mul_nonneg hc.le (Nat.cast_nonneg _)) (by positivity)
    exact add_le_add_right (Nat.cast_le.mpr ha) _
  have bounded (z : Fin m → ℝ) (i : Fin m) (hi : i ∈ storeyRej α lam z) :
      0 < R z ∧ A z < m ∧ z i ≤ V z := by
    have hi' := (Finset.mem_filter.mp hi).2
    have pos := Finset.card_pos.mpr ⟨i,hi⟩
    rw [AetherStorey.rej_card_eq_count z hα.1.le hlam.2] at pos
    refine ⟨pos, ?_, ?_⟩
    · let s := Finset.univ.filter (fun j => lam ≤ z j)
      have hni : i ∉ s := by simp [s, not_le.mpr hi'.2]
      have hs := (insert i s).card_le_univ
      rw [Finset.card_insert_of_notMem hni, Fintype.card_fin] at hs
      exact hs
    · simpa only [AetherStorey.threshold hm z α lam _ hlam.2] using hi'.1
  have base_le (z : Fin m → ℝ) (i : Fin m) (hi : i ∈ storeyRej α lam z)
      (hl : pmin ≤ z i) : base ≤ V z := by
    obtain ⟨hr,ha,hv⟩ := bounded z i hi
    refine max_le ?_ (hl.trans hv)
    have hden : 1 + (A z : ℝ) ≤ m := by exact_mod_cast (by omega : 1 + A z ≤ m)
    calc
      c / m ≤ c / (1 + (A z : ℝ)) := div_le_div_of_nonneg_left hc.le (by positivity) hden
      _ ≤ V z := div_le_div_of_nonneg_right
        (le_mul_of_one_le_right hc.le (by exact_mod_cast hr : (1 : ℝ) ≤ R z)) (by positivity)
  let w (k : ℕ) : ℝ := if k ≤ m then 1 / (1 + (k : ℝ)) else 0
  let d (k : ℕ) := w k - w (k+1)
  have dw k : 0 ≤ d k := by
    unfold d w
    split_ifs with h h' h'
    · exact sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity) (by push_cast; linarith))
    · rw [sub_zero]
      positivity
    · omega
    · simp
  let K := Finset.range (m+1)
  let D (k : ℕ) := {z : Fin m → ℝ | A z ≤ k}
  have md k : MeasurableSet (D k) := measurableSet_le mA measurable_const
  have ld k : IsLowerSet (D k) := fun _ _ h hy => (antiA _ _ h).trans hy
  have weight (z : Fin m → ℝ) :
      (∑ k ∈ K, if z ∈ D k then d k else 0) = 1 / (1 + (A z : ℝ)) := by
    have ha : A z ≤ m := by simpa [A,storeyA] using
      (Finset.univ.filter (fun j : Fin m => lam ≤ z j)).card_le_univ
    let f (k : ℕ) := w (max (A z) k)
    have hd k : (if z ∈ D k then d k else 0) = f k - f (k+1) := by
      by_cases h : A z ≤ k
      · simp [D,h,d,f,max_eq_right h,max_eq_right (h.trans (Nat.le_succ k))]
      · simp [D,h,f,max_eq_left (by omega : k ≤ A z),max_eq_left (by omega : k+1 ≤ A z)]
    simp_rw [hd]
    dsimp only [K]
    rw [Finset.sum_range_sub']
    simp [f,w,ha,max_eq_right (by omega : A z ≤ m+1)]
  let T := (((K.product K).image (fun q => c * (q.1 : ℝ) / (1 + (q.2 : ℝ)))).filter
    (fun x => 0 < x ∧ base ≤ x))
  have hT x (hx : x ∈ T) : 0 < x ∧ base ≤ x := (Finset.mem_filter.mp hx).2
  have hmV (z : Fin m → ℝ) (i : Fin m) (hr : i ∈ storeyRej α lam z) (hl : pmin ≤ z i) :
      V z ∈ T := by
    obtain ⟨hR,hA,hz⟩ := bounded z i hr
    have hr' : R z ≤ m := by
      rw [show R z = (storeyRej α lam z).card from (AetherStorey.rej_card_eq_count _ hα.1.le hlam.2).symm]
      simpa using (storeyRej α lam z).card_le_univ
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_image.mpr ⟨(R z,A z),Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (by omega),Finset.mem_range.mpr (by omega)⟩,rfl⟩,
      ?_,base_le z i hr hl⟩
    dsimp only [V]
    exact div_pos (mul_pos hc (Nat.cast_pos.mpr hR)) (by positivity)
  let S i k x := E i x ∩ p ⁻¹' (D k ∩ {z | V z = x})
  have ms i k x : MeasurableSet (S i k x) :=
    (measurableSet_le ((measurable_pi_apply i).comp hp) measurable_const).inter
      (((md k).inter (measurableSet_eq_fun mv measurable_const)).preimage hp)
  let G (i : Fin m) (k : ℕ) (x : ℝ) := (S i k x).indicator (fun _ => c * d k / x)
  have ig i k x : Integrable (G i k x) P := (integrable_const _).indicator (ms i k x)
  have gi i k x : (∫ ω, G i k x ω ∂P) = P.real (S i k x) * (c * d k / x) := by
    unfold G
    rw [integral_indicator (ms i k x), setIntegral_const, smul_eq_mul]
  have su i (hi : i ∈ H₀) x (hx : 0 < x) : P.real (E i x) ≤ x := by
    by_cases h : x ≤ 1
    · simpa [Measure.real, ENNReal.toReal_ofReal hx.le] using
        ENNReal.toReal_mono ENNReal.ofReal_ne_top (hsu i hi x ⟨hx.le,h⟩)
    · exact (measureReal_le_one).trans (le_of_not_ge h)
  have gbound i (hi : i ∈ H₀) k :
      (∑ x ∈ T, ∫ ω, G i k x ω ∂P) ≤ (c * d k) * Q i base (D k) := by
    calc
      _ ≤ ∑ x ∈ T, c * d k * Q i x (D k ∩ {z | V z = x}) := by
        apply Finset.sum_le_sum
        intro x hx
        rw [gi]
        have h := hT x hx
        have he := positiveMass i hi h.2
        change _ ≤ c * d k * (P.real (S i k x) / P.real (E i x))
        change P.real (S i k x) * (c * d k / x) ≤ _
        rw [← mul_div_assoc, ← mul_div_assoc, mul_comm (P.real (S i k x))]
        exact div_le_div_of_nonneg_left (mul_nonneg (mul_nonneg hc.le (dw k)) measureReal_nonneg)
          he (su i hi x h.1)
      _ = c * d k * ∑ x ∈ T, Q i x (D k ∩ {z | V z = x}) := (Finset.mul_sum ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (layer i hi V mv av (D k) (ld k) (md k) T hT)
        (mul_nonneg hc.le (dw k))
  have gpos i k x (hx : x ∈ T) ω : 0 ≤ G i k x ω :=
    Set.indicator_nonneg (fun _ _ => div_nonneg (mul_nonneg hc.le (dw k)) (hT x hx).1.le) ω
  let F (i : Fin m) (z : Fin m → ℝ) : ℝ :=
    if i ∈ storeyRej α lam z then 1 / max 1 ((storeyRej α lam z).card : ℝ) else 0
  have decomp z : fdp (storeyRej α lam z) H₀ = ∑ i ∈ H₀, F i z := by
    let r := storeyRej α lam z
    have eq : H₀.filter (· ∈ r) = r ∩ H₀ := by ext; simp [and_comm]
    change ((r ∩ H₀).card : ℝ) / _ = _
    rw [← eq, ← Finset.sum_boole (R := ℝ), Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    change (if i ∈ r then (1 : ℝ) else 0) / _ = if i ∈ r then 1 / _ else 0
    split <;> simp
  have pt i ω (hl : pmin ≤ p ω i) : F i (p ω) ≤ ∑ k ∈ K, ∑ x ∈ T, G i k x ω := by
    by_cases hr : i ∈ storeyRej α lam (p ω)
    · let z := p ω
      have hv := hmV z i hr hl
      have hb := bounded z i hr
      have hval : (1 : ℝ) ≤ R z := by exact_mod_cast hb.1
      have ev := (hT _ hv).1
      calc
        _ = c * (1 / (1 + (A z : ℝ))) / V z := by
          simp only [F, if_pos hr, AetherStorey.rej_card_eq_count _ hα.1.le hlam.2]
          change 1 / max 1 (R z : ℝ) = _
          rw [max_eq_right hval]
          dsimp only [V]
          field_simp [hc.ne', (show (R z : ℝ) ≠ 0 by linarith), (show 1 + (A z : ℝ) ≠ 0 by positivity)] <;> ring
        _ = ∑ k ∈ K, G i k (V z) ω := by
          rw [← weight, Finset.mul_sum, Finset.sum_div]
          apply Finset.sum_congr rfl
          intro k _
          by_cases hk : z ∈ D k
          · have hs : ω ∈ S i k (V z) := ⟨hb.2.2,hk,rfl⟩
            simp [G, hk, hs]
          · have hs : ω ∉ S i k (V z) := fun h => hk h.2.1
            simp [G,hk,hs]
        _ ≤ _ := Finset.sum_le_sum fun k _ => Finset.single_le_sum
          (fun x hx => gpos i k x hx ω) hv
    · simp only [F,if_neg hr]
      exact Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun x hx => gpos i k x hx ω
  have condWeight i (hi : i ∈ H₀) :
      (∑ k ∈ K, d k * Q i base (D k)) =
        ∫ ω, 1 / (1 + (A (p ω) : ℝ)) ∂(ProbabilityTheory.cond P (E i base)) := by
    let N := ProbabilityTheory.cond P (E i base)
    have me : MeasurableSet (E i base) := measurableSet_le ((measurable_pi_apply i).comp hp) measurable_const
    let h (k : ℕ) := (p ⁻¹' D k).indicator (fun _ => d k)
    have eq ω : 1 / (1 + (A (p ω) : ℝ)) = ∑ k ∈ K, h k ω := by
      simpa [h,Set.indicator,Set.mem_preimage] using (weight (p ω)).symm
    have ne : P (E i base) ≠ 0 := (hpos i hi).ne'
    letI : IsProbabilityMeasure N := ProbabilityTheory.cond_isProbabilityMeasure ne
    change _ = ∫ ω, _ ∂N
    simp_rw [eq]
    rw [integral_finsetSum K (fun k _ => (integrable_const _).indicator ((md k).preimage hp))]
    apply Finset.sum_congr rfl
    intro k _
    simp only [h,integral_indicator ((md k).preimage hp),setIntegral_const,smul_eq_mul]
    rw [mul_comm (d k)]
    congr 1
    simp [Q,Measure.real,N,ProbabilityTheory.cond_apply me,div_eq_mul_inv,mul_comm]
  unfold fdr
  calc
    _ ≤ ∫ ω, ∑ i ∈ H₀, ∑ k ∈ K, ∑ x ∈ T, G i k x ω ∂P := by
      apply integral_mono_of_nonneg (ae_of_all _ fun ω => by unfold fdp; positivity)
        (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ =>
          integrable_finsetSum _ fun x _ => ig i k x)
      filter_upwards [(H₀.eventually_all.mpr hlb)] with ω hω
      exact (decomp _).le.trans (Finset.sum_le_sum fun i hi => pt i ω (hω i hi))
    _ = ∑ i ∈ H₀, ∑ k ∈ K, ∑ x ∈ T, ∫ ω, G i k x ω ∂P := by
      rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun k _ =>
        integrable_finsetSum _ fun x _ => ig i k x)]
      apply Finset.sum_congr rfl
      intro i _
      rw [integral_finsetSum K (fun k _ => integrable_finsetSum T fun x _ => ig i k x)]
      exact Finset.sum_congr rfl fun k _ => integral_finsetSum T fun x _ => ig i k x
    _ ≤ ∑ i ∈ H₀, ∑ k ∈ K, c * d k * Q i base (D k) :=
      Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun k _ => gbound i hi k
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      simp_rw [mul_assoc]
      rw [← Finset.mul_sum,condWeight i hi]
      exact mul_assoc _ _ _

end ConformalOutlierTesting
