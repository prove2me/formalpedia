-- Prove2me | solution 1 for levyPositiveClosedIntervalHittingTimesIncreaseToExactNonzeroPointV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T19:38:09.728814+00:00
-- url     : https://prove2.me/submissions/b5074386-a109-4665-b03e-42884c23143c

import Mathlib
import Theorems.hex_72.hex_40.Thm_Kyprianou_Ch03_quasiLeftContinuousAlongStoppingTimes
import Definitions.hex_9c.hex_c1.Def_Kyprianou_Ch03_EntryAndHittingTimes
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal Topology ENNReal
set_option autoImplicit false

theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration NNReal (inferInstance : MeasurableSpace Ω))
    (X : NNReal → Ω → ℝ) (hX : IsLevyProcess X P)
    (hF : Kyprianou.Ch03.IsCompletedNaturalFiltration P X F)
    (hZero : ∀ᵐ w ∂P, X 0 w = 0)
    (hRight : ∀ᵐ w ∂P, ∀ t, ContinuousWithinAt (fun u => X u w) (Ici t) t)
    (x : ℝ) (hx : x ≠ 0) (r : ℕ → ℝ) (hr : ∀ n, 0 ≤ r n)
    (hrM : Antitone r) (hrT : Tendsto r atTop (𝓝 0))
    (hStop : ∀ n, IsStoppingTime F (Kyprianou.Ch03.firstHittingTime X (Icc (x-r n) (x+r n)))) :
    ∀ᵐ w ∂P, Tendsto (fun n => Kyprianou.Ch03.firstHittingTime X (Icc (x-r n) (x+r n)) w)
      atTop (𝓝 (Kyprianou.Ch03.firstHittingTime X {x} w)) := by
  have positiveClosedHittingTimePrecludesEarlierContactAndAttainsClosedSetV1
      {Ω : Type} (X : NNReal → Ω → ℝ) (w : Ω) (B : Set ℝ) (hB : IsClosed B)
      (hX : ∀ t, ContinuousWithinAt (fun u => X u w) (Ici t) t) :
      (∀ t : NNReal, 0 < t → X t w ∈ B →
        Kyprianou.Ch03.firstHittingTime X B w ≤ (t : WithTop NNReal)) ∧
      (∀ s : NNReal, Kyprianou.Ch03.firstHittingTime X B w = (s:WithTop NNReal) → X s w ∈ B) := by
    let S := {t : NNReal | 0 < t ∧ X t w ∈ B}
    have hS : BddBelow S := ⟨0,fun _ _ => zero_le⟩
    change (∀ t : NNReal, 0 < t → X t w ∈ B →
      sInf ((fun t : NNReal => (t : WithTop NNReal)) '' S) ≤ t) ∧ _
    refine ⟨?_,?_⟩
    · intro t ht htB
      exact sInf_le ⟨t,⟨ht,htB⟩,rfl⟩
    · intro t hn
      change sInf ((fun z : NNReal => (z : WithTop NNReal)) '' S) = t at hn
      have hne : S.Nonempty := by
        by_contra! he
        exact WithTop.coe_ne_top (by simpa only [he, image_empty, sInf_empty] using hn.symm)
      rw [← WithTop.coe_sInf' hne hS,WithTop.coe_inj] at hn
      have hcl : t ∈ closure S := hn ▸ csInf_mem_closure hne hS
      have hsub : S ⊆ Ici t := by
        intro u hu
        exact hn ▸ csInf_le hS hu
      have hc := ((hX t).mono hsub).mem_closure hcl (show MapsTo (fun u => X u w) S B from fun u hu => hu.2)
      rwa [hB.closure_eq] at hc


  let T (n : ℕ) := Kyprianou.Ch03.firstHittingTime X (Icc (x-r n) (x+r n))
  let A := Kyprianou.Ch03.firstHittingTime X {x}
  let S (w : Ω) := ⨆ n, T n w
  let tS (w : Ω) : NNReal := (S w).untopD 0
  let tT (n : ℕ) (w : Ω) : NNReal := (T n w).untopD 0
  have htS (w : Ω) (hw : S w ≠ ⊤) : S w = (tS w : WithTop NNReal) := by
    obtain ⟨s,hs⟩ := WithTop.ne_top_iff_exists.mp hw
    simp only [tS,← hs,WithTop.untopD_coe]
  have htT (n : ℕ) (w : Ω) (hw : T n w ≠ ⊤) : T n w = (tT n w : WithTop NNReal) := by
    obtain ⟨s,hs⟩ := WithTop.ne_top_iff_exists.mp hw
    simp only [tT,← hs,WithTop.untopD_coe]
  have hmono (w : Ω) : Monotone (fun n => T n w) := by
    intro j n hj
    apply sInf_le_sInf
    rintro y ⟨u,⟨hu,hb⟩,rfl⟩
    have hb' : X u w ∈ Icc (x-r j) (x+r j) :=
      ⟨by linarith [hb.1, hrM hj], by linarith [hb.2,hrM hj]⟩
    exact ⟨u,⟨hu,hb'⟩,rfl⟩
  have hlim (w : Ω) : Tendsto (fun n => T n w) atTop (𝓝 (S w)) := tendsto_atTop_iSup (hmono w)
  have hSA (w : Ω) : S w ≤ A w := by
    apply iSup_le
    intro n
    apply sInf_le_sInf
    rintro y ⟨u,⟨hu,hb⟩,rfl⟩
    have he : X u w = x := mem_singleton_iff.mp hb
    have hm : X u w ∈ Icc (x-r n) (x+r n) := by rw [he]; exact ⟨by linarith [hr n],by linarith [hr n]⟩
    exact ⟨u,⟨hu,hm⟩,rfl⟩
  have hSStop : IsStoppingTime F S := by
    intro t
    have he : {w | S w ≤ (t:WithTop NNReal)} =
        ⋂ n, {w | T n w ≤ (t:WithTop NNReal)} := by
      apply Set.ext
      intro w
      simp only [mem_setOf_eq,mem_iInter,S]
      exact iSup_le_iff
    rw [he]
    exact MeasurableSet.iInter (fun n => hStop n t)
  have hqlc := (Kyprianou.Ch03.quasiLeftContinuousAlongStoppingTimes P F X hX hF
    S T tS tT (fun w hw => htS w (bne_iff_ne.mp hw))
    (fun n w hw => htT n w (bne_iff_ne.mp hw)) hSStop hStop
    (Eventually.of_forall hmono) (Eventually.of_forall hlim)).1
  filter_upwards [hqlc,hRight,hZero] with w hq hw hz
  have he : A w = S w := by
    refine le_antisymm ?_ (hSA w)
    by_cases htop : S w = ⊤
    · simp [htop]
    · have hq' := hq (bne_iff_ne.mpr htop)
      have hcontact (n : ℕ) : X (tT n w) w ∈ Icc (x-r n) (x+r n) := by
        have hne : T n w ≠ ⊤ := ne_top_of_le_ne_top htop (le_iSup (fun j => T j w) n)
        exact (positiveClosedHittingTimePrecludesEarlierContactAndAttainsClosedSetV1
          X w _ isClosed_Icc hw).2 _ (htT n w hne)
      have hb (n : ℕ) : |X (tT n w) w - x| ≤ r n := by
        exact abs_le.mpr ⟨by linarith [(hcontact n).1],by linarith [(hcontact n).2]⟩
      have hba : Tendsto (fun n => |X (tT n w) w - x|) atTop (𝓝 |X (tS w) w - x|) :=
        (continuous_abs.tendsto _).comp (hq'.sub tendsto_const_nhds)
      have hbc : |X (tS w) w - x| ≤ 0 :=
        le_of_tendsto_of_tendsto hba hrT (Eventually.of_forall hb)
      have hContact : X (tS w) w = x := by
        exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hbc (abs_nonneg _)))
      have hspos : 0 < tS w := by
        by_contra! hn
        have h0 : tS w = 0 := le_antisymm hn zero_le
        rw [h0,hz] at hContact
        exact hx hContact.symm
      rw [htS w htop]
      exact (positiveClosedHittingTimePrecludesEarlierContactAndAttainsClosedSetV1
        X w {x} isClosed_singleton hw).1 _ hspos (mem_singleton_iff.mpr hContact)
  change Tendsto (fun n => T n w) atTop (𝓝 (A w))
  rw [he]
  exact hlim w
