-- Prove2me | solution 1 for Mata2024.Bridges.finitePrefixRectangleMeasureExt
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T18:42:45.085563+00:00
-- url     : https://prove2.me/submissions/0d6494fc-b0ce-43be-a77d-a21b001dad79

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
set_option autoImplicit false

theorem solution {A B C : Type} [mA : MeasurableSpace A] [mB : MeasurableSpace B] [mC : MeasurableSpace C]
    (μ ν : Measure (A × (ℕ → B×C))) [IsFiniteMeasure μ]
    (h : ∀ (T : Set A) (n : ℕ) (D : ℕ → Set B) (F : ℕ → Set C),
      MeasurableSet T → (∀ k < n, MeasurableSet (D k)) → (∀ k < n, MeasurableSet (F k)) →
      μ (T ×ˢ {z | ∀ k < n, (z k).1 ∈ D k ∧ (z k).2 ∈ F k}) =
        ν (T ×ˢ {z | ∀ k < n, (z k).1 ∈ D k ∧ (z k).2 ∈ F k})) : μ = ν := by
  classical
  let L : Set (Set (A × (ℕ → B×C))) := {s | ∃ (T : Set A) (n : ℕ) (D : ℕ → Set B) (F : ℕ → Set C),
    MeasurableSet T ∧ (∀ k < n, MeasurableSet (D k)) ∧ (∀ k < n, MeasurableSet (F k)) ∧
      s = T ×ˢ {z | ∀ k < n, (z k).1 ∈ D k ∧ (z k).2 ∈ F k}}
  have hL : IsPiSystem L := by
    rintro _ ⟨T,n,D,F,hT,hD,hF,rfl⟩ _ ⟨T',n',D',F',hT',hD',hF',rfl⟩ _
    let U (k : ℕ) := (if k < n then D k else univ) ∩ (if k < n' then D' k else univ)
    let V (k : ℕ) := (if k < n then F k else univ) ∩ (if k < n' then F' k else univ)
    refine ⟨T∩T',max n n',U,V,hT.inter hT',?_,?_,?_⟩
    · intro k _
      apply MeasurableSet.inter
      · split_ifs with h
        · exact hD k h
        · exact MeasurableSet.univ
      · split_ifs with h
        · exact hD' k h
        · exact MeasurableSet.univ
    · intro k _
      apply MeasurableSet.inter
      · split_ifs with h
        · exact hF k h
        · exact MeasurableSet.univ
      · split_ifs with h
        · exact hF' k h
        · exact MeasurableSet.univ
    · ext p
      simp only [mem_inter_iff,mem_prod,mem_setOf_eq]
      constructor
      · rintro ⟨⟨ha,hb⟩,⟨ha',hb'⟩⟩
        refine ⟨⟨ha,ha'⟩,fun k _ => ?_⟩
        by_cases le : k < n <;> by_cases le' : k < n' <;>
          simp [U,V,le,le',hb,hb']
      · rintro ⟨⟨ha,ha'⟩,hb⟩
        refine ⟨⟨ha,fun k hk => ?_⟩,⟨ha',fun k hk => ?_⟩⟩
        · have H := hb k (hk.trans_le (le_max_left _ _))
          simpa only [U,V,if_pos hk,mem_inter_iff] using And.intro H.1.1 H.2.1
        · have H := hb k (hk.trans_le (le_max_right _ _))
          simpa only [U,V,if_pos hk,mem_inter_iff] using And.intro H.1.2 H.2.2
  have hm (s : Set (A × (ℕ → B×C))) (hs : s ∈ L) : MeasurableSet s := by
    obtain ⟨T,n,D,F,hT,hD,hF,rfl⟩ := hs
    apply hT.prod
    have H (k : Fin n) : MeasurableSet {z : ℕ → B×C | (z k).1 ∈ D k ∧ (z k).2 ∈ F k} :=
      ((hD k k.isLt).preimage (measurable_fst.comp (measurable_pi_apply k.val))).inter
      ((hF k k.isLt).preimage (measurable_snd.comp (measurable_pi_apply k.val)))
    have hh := MeasurableSet.iInter H
    convert hh using 1
    ext z
    constructor
    · intro hz
      exact mem_iInter.mpr (fun k => hz k k.isLt)
    · intro hz k hk
      exact mem_iInter.mp hz ⟨k,hk⟩
  have hgen : (inferInstance : MeasurableSpace (A × (ℕ → B×C))) = MeasurableSpace.generateFrom L := by
    apply le_antisymm _ (MeasurableSpace.generateFrom_le hm)
    have hFst : Measurable[MeasurableSpace.generateFrom L] (Prod.fst : A × (ℕ → B×C) → A) := by
      intro T hT
      apply MeasurableSpace.measurableSet_generateFrom
      exact ⟨T,0,fun _ => univ,fun _ => univ,hT,(by simp),(by simp),by ext; simp⟩
    have hSnd : Measurable[MeasurableSpace.generateFrom L] (Prod.snd : A × (ℕ → B×C) → (ℕ → B×C)) := by
      refine @measurable_pi_lambda (A × (ℕ → B×C)) ℕ (fun _ => B×C) (MeasurableSpace.generateFrom L) (fun _ => inferInstance) (fun z k => z.2 k) ?_
      intro k
      let g (z : A × (ℕ → B×C)) : B×C := z.2 k
      change Measurable[MeasurableSpace.generateFrom L] g
      have hB : Measurable[MeasurableSpace.generateFrom L] (fun z => (g z).1) := by
        intro T hT
        apply MeasurableSpace.measurableSet_generateFrom
        refine ⟨univ,k+1,fun j => if j = k then T else univ,fun _ => univ,MeasurableSet.univ,?_,?_,?_⟩
        · intro j _
          by_cases hj : j=k <;> simp [hj,hT]
        · intro j _; exact MeasurableSet.univ
        · ext z
          simp only [mem_preimage,mem_prod,mem_univ,true_and,mem_setOf_eq,g]
          exact ⟨fun hz j _ => by by_cases hj:j=k <;> simp [hj,hz],
            fun hz => by simpa using hz k (Nat.lt_succ_self k)⟩
      have hC : Measurable[MeasurableSpace.generateFrom L] (fun z => (g z).2) := by
        intro T hT
        apply MeasurableSpace.measurableSet_generateFrom
        refine ⟨univ,k+1,fun _ => univ,fun j => if j = k then T else univ,MeasurableSet.univ,?_,?_,?_⟩
        · intro j _; exact MeasurableSet.univ
        · intro j _
          by_cases hj : j=k <;> simp [hj,hT]
        · ext z
          simp only [mem_preimage,mem_prod,mem_univ,true_and,mem_setOf_eq,g]
          exact ⟨fun hz j _ => by by_cases hj:j=k <;> simp [hj,hz],
            fun hz => by simpa using hz k (Nat.lt_succ_self k)⟩
      exact hB.prodMk hC
    simpa only [show (fun z : A × (ℕ → B×C) => (z.1,z.2)) = id by rfl,MeasurableSpace.comap_id] using (hFst.prodMk hSnd).comap_le
  have hU : (univ : Set (A × (ℕ → B×C))) ∈ L :=
    ⟨univ,0,fun _ => univ,fun _ => univ,MeasurableSet.univ,(by simp),(by simp),by ext; simp⟩
  refine Measure.ext_of_generateFrom_of_cover_subset (T:={univ}) hgen hL
    (Set.singleton_subset_iff.mpr hU) (countable_singleton _) (by simp)
    (fun s _ => measure_ne_top μ s) ?_
  rintro _ ⟨T,n,D,F,hT,hD,hF,rfl⟩
  exact h T n D F hT hD hF
