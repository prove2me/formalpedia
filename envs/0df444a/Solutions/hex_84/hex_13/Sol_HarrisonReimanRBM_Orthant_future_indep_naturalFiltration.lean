-- Prove2me | solution 1 for HarrisonReimanRBM.Orthant.future_indep_naturalFiltration
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:23:43.522635+00:00
-- url     : https://prove2.me/submissions/7aaa3617-f2fd-4a44-8fa2-c35db41f595a

import Mathlib
import Definitions.hex_17.hex_fa.Def_Reiman84_QueueLength_Paths
import Definitions.hex_4d.hex_23.Def_HarrisonReimanRBM_Orthant_Basic
import Definitions.hex_57.hex_0a.Def_HarrisonReimanRBM_Orthant_Process

open MeasureTheory ProbabilityTheory Reiman84.QueueLength HarrisonReimanRBM.Orthant

namespace RBMInd

lemma indep_sup_left {Ω : Type} {m1 m2 m3 mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (h1 : m1 ≤ mΩ) (h2 : m2 ≤ mΩ) (h3 : m3 ≤ mΩ)
    (h123 : Indep m1 (m2 ⊔ m3) μ) (h23 : Indep m2 m3 μ) : Indep (m1 ⊔ m2) m3 μ := by
  let p : Set (Set Ω) := {t | ∃ a b, MeasurableSet[m1] a ∧ MeasurableSet[m2] b ∧ t = a ∩ b}
  have hp : IsPiSystem p := by
    rintro _ ⟨a, b, ha, hb, rfl⟩ _ ⟨a', b', ha', hb', rfl⟩ _
    refine ⟨a ∩ a', b ∩ b', ha.inter ha', hb.inter hb', ?_⟩
    ext x; simp only [Set.mem_inter_iff]; tauto
  have hgen : m1 ⊔ m2 = MeasurableSpace.generateFrom p := by
    apply le_antisymm
    · refine sup_le ?_ ?_
      · intro a ha
        exact MeasurableSpace.measurableSet_generateFrom ⟨a, Set.univ, ha, MeasurableSet.univ,
          by simp⟩
      · intro b hb
        exact MeasurableSpace.measurableSet_generateFrom ⟨Set.univ, b, MeasurableSet.univ, hb,
          by simp⟩
    · apply MeasurableSpace.generateFrom_le
      rintro _ ⟨a, b, ha, hb, rfl⟩
      exact (le_sup_left (b := m2) _ ha).inter (le_sup_right (a := m1) _ hb)
  have hp3 : IsPiSystem {t | MeasurableSet[m3] t} :=
    fun s hs t ht _ => @MeasurableSet.inter Ω m3 s t hs ht
  refine IndepSets.indep (sup_le h1 h2) h3 hp hp3 hgen (@MeasurableSpace.generateFrom_measurableSet Ω m3).symm ?_
  rw [IndepSets_iff]
  rintro _ c ⟨a, b, ha, hb, rfl⟩ hc
  have e1 := (Indep_iff _ _ _).1 h123 a (b ∩ c) ha
    ((le_sup_left (b := m3) _ hb).inter (le_sup_right (a := m2) _ hc))
  have e2 := (Indep_iff _ _ _).1 h123 a b ha (le_sup_left (b := m3) _ hb)
  have e3 := (Indep_iff _ _ _).1 h23 b c hb hc
  rw [Set.inter_assoc, e1, e3, e2, mul_assoc]

lemma finite_indep {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {K : ℕ} {ξ : Ω → ℝ → Fin K → ℝ} (hmeas : ∀ t, Measurable (fun ω => ξ ω t))
    (h0 : ∀ ω, ξ ω 0 = 0)
    (hinc : ∀ (m : ℕ) (τ : Fin (m + 1) → ℝ), 0 ≤ τ 0 → Monotone τ →
      iIndepFun (fun (i : Fin m) (ω : Ω) => ξ ω (τ i.succ) - ξ ω (τ i.castSucc)) P)
    (s : ℝ) (hs : 0 ≤ s) (A B : Finset ℝ) (hA : ∀ r ∈ A, r ∈ Set.Icc 0 s)
    (hB : ∀ v ∈ B, s ≤ v) :
    Indep (⨆ r ∈ A, MeasurableSpace.comap (fun ω => ξ ω r) inferInstance)
      (⨆ v ∈ B, MeasurableSpace.comap (fun ω => ξ ω v - ξ ω s) inferInstance) P := by
  classical
  set T : Finset ℝ := insert 0 (insert s (A ∪ B)) with hT
  have hTpos : ∀ t ∈ T, 0 ≤ t := by
    intro t ht
    simp only [hT, Finset.mem_insert, Finset.mem_union] at ht
    rcases ht with rfl | rfl | h | h
    · exact le_rfl
    · exact hs
    · exact (hA t h).1
    · exact hs.trans (hB t h)
  set n := T.card with hn
  have hnpos : 0 < n := Finset.card_pos.2 ⟨0, by simp [hT]⟩
  set e := T.orderEmbOfFin hn.symm with he
  set m := n - 1 with hm
  let σ : ℕ → ℝ := fun i => e ⟨min i m, by omega⟩
  have hσmono : Monotone σ := by
    intro i j hij
    apply e.monotone
    show min i m ≤ min j m
    exact min_le_min_right m hij
  have hσstrict : ∀ i j, i ≤ m → j ≤ m → i < j → σ i < σ j := by
    intro i j hi hj hij
    apply e.strictMono
    show min i m < min j m
    rw [min_eq_left hi, min_eq_left hj]; exact hij
  have hσval : ∀ j (hj : j < n), σ j = e ⟨j, hj⟩ := by
    intro j hj
    show e ⟨min j m, _⟩ = e ⟨j, hj⟩
    congr 2; omega
  have hσmem : ∀ t ∈ T, ∃ j ≤ m, σ j = t := by
    intro t ht
    have : t ∈ Set.range e := by
      rw [he, Finset.range_orderEmbOfFin]; exact ht
    obtain ⟨⟨j, hj⟩, rfl⟩ := this
    exact ⟨j, by omega, hσval j hj⟩
  have hσT : ∀ j, σ j ∈ T := fun j => Finset.orderEmbOfFin_mem T hn.symm _
  have hσ0 : σ 0 = 0 := by
    obtain ⟨j, -, hj⟩ := hσmem 0 (by simp [hT])
    exact le_antisymm (hj ▸ hσmono (Nat.zero_le j)) (hTpos _ (hσT 0))
  obtain ⟨k, hkm, hk⟩ := hσmem s (by simp [hT])
  let D : Fin m → Ω → Fin K → ℝ := fun i ω => ξ ω (σ (i.val + 1)) - ξ ω (σ i.val)
  have hDm : ∀ i, Measurable (D i) := fun i => (hmeas _).sub (hmeas _)
  have hind : iIndepFun D P :=
    hinc m (fun i => σ i.val) (by simp [hσ0]) (fun i j hij => hσmono hij)
  have hiind : iIndep (fun i => MeasurableSpace.comap (D i) inferInstance) P :=
    (iIndepFun_iff_iIndep _ _ _).1 hind
  set Sp : Set (Fin m) := {i | i.val < k}
  set Sf : Set (Fin m) := {i | k ≤ i.val}
  have hdisj : Disjoint Sp Sf := by
    rw [Set.disjoint_left]; intro i h1 h2; simp only [Sp, Sf, Set.mem_setOf_eq] at h1 h2; omega
  have hMind := indep_iSup_of_disjoint (fun i => (hDm i).comap_le) hiind hdisj
  have htel : ∀ j ω, ξ ω (σ j) = ∑ i ∈ Finset.range j, (ξ ω (σ (i + 1)) - ξ ω (σ i)) := by
    intro j ω
    rw [Finset.sum_range_sub (fun i => ξ ω (σ i)), hσ0, h0, sub_zero]
  have hDmeas : ∀ (S : Set (Fin m)) (i : ℕ) (hi : i < m), (⟨i, hi⟩ : Fin m) ∈ S →
      Measurable[⨆ i ∈ S, MeasurableSpace.comap (D i) inferInstance]
        (fun ω => ξ ω (σ (i + 1)) - ξ ω (σ i)) := by
    intro S i hi hS
    rw [measurable_iff_comap_le]
    exact le_iSup₂ (f := fun i (_ : i ∈ S) => MeasurableSpace.comap (D i) inferInstance)
      ⟨i, hi⟩ hS
  refine indep_of_indep_of_le_right (indep_of_indep_of_le_left hMind ?_) ?_
  · refine iSup₂_le fun r hr => ?_
    obtain ⟨j, hjm, rfl⟩ := hσmem r (by simp [hT, hr])
    have hjk : j ≤ k := by
      by_contra h
      have := hσstrict k j hkm hjm (by omega)
      have := (hA _ hr).2
      linarith
    rw [← measurable_iff_comap_le]
    have : (fun ω => ξ ω (σ j)) =
        fun ω => ∑ i ∈ Finset.range j, (ξ ω (σ (i + 1)) - ξ ω (σ i)) := funext (htel j)
    rw [this]
    refine Finset.measurable_sum _ fun i hi => ?_
    have hi' := Finset.mem_range.1 hi
    exact hDmeas Sp i (by omega) (by simp only [Sp, Set.mem_setOf_eq]; omega)
  · refine iSup₂_le fun v hv => ?_
    obtain ⟨j, hjm, rfl⟩ := hσmem v (by simp [hT, hv])
    have hjk : k ≤ j := by
      by_contra h
      have := hσstrict j k hjm hkm (by omega)
      have := hB _ hv
      linarith
    rw [← measurable_iff_comap_le]
    have : (fun ω => ξ ω (σ j) - ξ ω s) =
        fun ω => ∑ i ∈ Finset.Ico k j, (ξ ω (σ (i + 1)) - ξ ω (σ i)) := by
      funext ω
      rw [Finset.sum_Ico_eq_sub _ hjk, ← htel j ω, ← htel k ω, hk]
    rw [this]
    refine Finset.measurable_sum _ fun i hi => ?_
    have hi' := Finset.mem_Ico.1 hi
    exact hDmeas Sf i (by omega) (by simp only [Sf, Set.mem_setOf_eq]; omega)

end RBMInd

open RBMInd

theorem solution {K : ℕ} (b : Fin K → ℝ)
    (A : Matrix (Fin K) (Fin K) ℝ) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (X₀ : Ω → Fin K → ℝ) (ξ X : Ω → ℝ → Fin K → ℝ) (hX₀ : Measurable X₀)
    (hξ : IsDriftedBM b A P ξ) (hind : IndepFun X₀ ξ P) (hX : ∀ ω t, X ω t = X₀ ω + ξ ω t)
    (s : ℝ) (hs : 0 ≤ s) :
    Indep (naturalFiltration X s)
      (MeasurableSpace.comap (fun ω u => ξ ω (s + max u 0) - ξ ω s) inferInstance) P := by
  classical
  obtain ⟨hprob, hmeas, h0, -, hinc, -⟩ := hξ
  let m1 : Finset ℝ → MeasurableSpace Ω := fun I =>
    ⨆ r ∈ I.filter (fun r => r ∈ Set.Icc (0:ℝ) s),
      MeasurableSpace.comap (fun ω => X ω r) inferInstance
  let m2 : Finset ℝ → MeasurableSpace Ω := fun J =>
    ⨆ u ∈ J, MeasurableSpace.comap (fun ω => ξ ω (s + max u 0) - ξ ω s) inferInstance
  have hXm : ∀ r, Measurable (fun ω => X ω r) := by
    intro r
    have : (fun ω => X ω r) = fun ω => X₀ ω + ξ ω r := funext fun ω => hX ω r
    rw [this]; exact hX₀.add (hmeas r)
  have hm1le : ∀ I, m1 I ≤ (inferInstance : MeasurableSpace Ω) :=
    fun I => iSup₂_le fun r _ => (hXm r).comap_le
  have hm2le : ∀ J, m2 J ≤ (inferInstance : MeasurableSpace Ω) :=
    fun J => iSup₂_le fun u _ => ((hmeas _).sub (hmeas s)).comap_le
  have hpair : ∀ I J, Indep (m1 I) (m2 J) P := by
    intro I J
    set A' := I.filter (fun r => r ∈ Set.Icc (0:ℝ) s)
    set B' := J.image (fun u => s + max u 0)
    have hA' : ∀ r ∈ A', r ∈ Set.Icc 0 s := fun r hr => (Finset.mem_filter.1 hr).2
    have hB' : ∀ v ∈ B', s ≤ v := by
      intro v hv
      obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 hv
      linarith [le_max_right u 0]
    have hfin := finite_indep hmeas h0 hinc s hs A' B' hA' hB'
    have hGle : (⨆ r ∈ A', MeasurableSpace.comap (fun ω => ξ ω r) inferInstance) ≤ (inferInstance : MeasurableSpace Ω) :=
      iSup₂_le fun r _ => (hmeas r).comap_le
    have hHle : (⨆ v ∈ B', MeasurableSpace.comap (fun ω => ξ ω v - ξ ω s) inferInstance) ≤ (inferInstance : MeasurableSpace Ω) :=
      iSup₂_le fun v _ => ((hmeas v).sub (hmeas s)).comap_le
    have hξc : Measurable[MeasurableSpace.comap ξ inferInstance] ξ :=
      Measurable.of_comap_le le_rfl
    have hGH : (⨆ r ∈ A', MeasurableSpace.comap (fun ω => ξ ω r) inferInstance) ⊔ (⨆ v ∈ B', MeasurableSpace.comap (fun ω => ξ ω v - ξ ω s) inferInstance) ≤ MeasurableSpace.comap ξ inferInstance := by
      refine sup_le (iSup₂_le fun r _ => ?_) (iSup₂_le fun v _ => ?_)
      · exact measurable_iff_comap_le.1 ((measurable_pi_apply r).comp hξc)
      · exact measurable_iff_comap_le.1
          (((measurable_pi_apply v).comp hξc).sub ((measurable_pi_apply s).comp hξc))
    have h0GH : Indep (MeasurableSpace.comap X₀ inferInstance) ((⨆ r ∈ A', MeasurableSpace.comap (fun ω => ξ ω r) inferInstance) ⊔ (⨆ v ∈ B', MeasurableSpace.comap (fun ω => ξ ω v - ξ ω s) inferInstance)) P :=
      indep_of_indep_of_le_right ((IndepFun_iff_Indep _ _ _).1 hind) hGH
    have hmain := indep_sup_left hX₀.comap_le hGle hHle h0GH hfin
    refine indep_of_indep_of_le_right (indep_of_indep_of_le_left hmain ?_) ?_
    · refine iSup₂_le fun r hr => ?_
      have hrA : r ∈ A' := hr
      rw [← measurable_iff_comap_le]
      have : (fun ω => X ω r) = fun ω => X₀ ω + ξ ω r := funext fun ω => hX ω r
      rw [this]
      have h1 : Measurable[MeasurableSpace.comap X₀ inferInstance ⊔ (⨆ r ∈ A', MeasurableSpace.comap (fun ω => ξ ω r) inferInstance)] X₀ :=
        Measurable.of_comap_le le_sup_left
      have h2 : Measurable[MeasurableSpace.comap X₀ inferInstance ⊔ (⨆ r ∈ A', MeasurableSpace.comap (fun ω => ξ ω r) inferInstance)] (fun ω => ξ ω r) :=
        Measurable.of_comap_le (le_trans (le_iSup₂ (f := fun r (_ : r ∈ A') =>
          MeasurableSpace.comap (fun ω => ξ ω r) inferInstance) r hrA) le_sup_right)
      exact h1.add h2
    · refine iSup₂_le fun u hu => ?_
      exact le_iSup₂ (f := fun v (_ : v ∈ B') =>
          MeasurableSpace.comap (fun ω => ξ ω v - ξ ω s) inferInstance) (s + max u 0)
        (Finset.mem_image_of_mem _ hu)
  have hm1mono : Monotone m1 := by
    intro I I' hII
    exact biSup_mono fun r hr => Finset.filter_subset_filter _ hII hr
  have hm2mono : Monotone m2 := by
    intro J J' hJJ
    exact biSup_mono fun u hu => hJJ hu
  have hstep : ∀ J, Indep (⨆ I, m1 I) (m2 J) P := fun J =>
    indep_iSup_of_monotone (fun I => hpair I J) hm1le (hm2le J) hm1mono
  have hfull : Indep (⨆ I, m1 I) (⨆ J, m2 J) P :=
    (indep_iSup_of_monotone (fun J => (hstep J).symm) hm2le (iSup_le hm1le) hm2mono).symm
  refine indep_of_indep_of_le_right (indep_of_indep_of_le_left hfull ?_) ?_
  · refine iSup₂_le fun r hr => ?_
    refine le_trans ?_ (le_iSup m1 {r})
    exact le_iSup₂ (f := fun r' (_ : r' ∈ ({r} : Finset ℝ).filter
      (fun r => r ∈ Set.Icc (0:ℝ) s)) => MeasurableSpace.comap (fun ω => X ω r') inferInstance)
      r (by simp only [Finset.mem_filter, Finset.mem_singleton]; exact ⟨trivial, hr⟩)
  · rw [← measurable_iff_comap_le]
    refine @measurable_pi_lambda Ω ℝ (fun _ => Fin K → ℝ) (⨆ J, m2 J) _ _ fun u => ?_
    refine Measurable.of_comap_le (le_trans ?_ (le_iSup m2 {u}))
    exact le_iSup₂ (f := fun u' (_ : u' ∈ ({u} : Finset ℝ)) =>
      MeasurableSpace.comap (fun ω => ξ ω (s + max u' 0) - ξ ω s) inferInstance) u (by simp)
