-- Prove2me | solution 1 for Kyprianou.Ch05.killedPotential_shiftedChunk_lattice_badTimes_countable
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-11-27T07:06:22.968942+00:00
-- url     : https://prove2.me/submissions/964f5f42-97ac-40aa-b458-df095f5060b0

import Mathlib
import Theorems.hex_6c.hex_d6.Thm_Kyprianou_Ch05_killedSubordinator_fixedTime_noAtoms_of_infiniteActivity
import Theorems.hex_76.hex_e2.Thm_Kyprianou_Ch05_killedPotential_shiftedChunk_atom_classification
import Theorems.hex_66.hex_f0.Thm_PhysMeasureBasis_countable_atoms
import Mathlib.MeasureTheory.Group.Convolution
import Definitions.hex_fb.hex_2b.Def_Kyprianou_Ch03_IsSubordinator
import Definitions.hex_9c.hex_c1.Def_Kyprianou_Ch03_EntryAndHittingTimes
import Definitions.hex_d8.hex_0e.Def_Kyprianou_Ch05_RenewalMeasure
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
open MeasureTheory Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch05

/-- Atom extraction: a set-valued event of positive measure over a countable
value set forces an atom of the marginal at one of the values. Pure measure
theory; no measurability is needed since these are outer measures. -/
private lemma exists_atom_of_measure_preimage_ne_zero
    {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega)
    (f : Omega → Real) (S : Set Real) (hS : S.Countable)
    (hne : P (f ⁻¹' S) ≠ 0) :
    ∃ x ∈ S, P (f ⁻¹' {x}) ≠ 0 := by
  by_contra hcon
  push_neg at hcon
  apply hne
  have hunion : f ⁻¹' S = ⋃ x ∈ S, f ⁻¹' {x} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_singleton_iff]
    constructor
    · intro hω
      exact ⟨f ω, hω, rfl⟩
    · rintro ⟨x, hxS, rfl⟩
      exact hxS
  rw [hunion]
  exact (measure_biUnion_null_iff hS).mpr hcon

/-- Convert a list of reals, all lying in a set `A`, into a finite sum over
the subtype `↥A` with the same total. -/
private lemma exists_finsum_subtype {A : Set Real} (l : List Real)
    (hl : ∀ y ∈ l, y ∈ A) :
    ∃ (k : ℕ) (f : Fin k → A), ∑ i, ((f i : A) : Real) = l.sum := by
  induction l with
  | nil => exact ⟨0, fun i => Fin.elim0 i, by simp⟩
  | cons y ys ih =>
    obtain ⟨k, f, hf⟩ := ih (fun z hz => hl z (List.mem_cons_of_mem y hz))
    refine ⟨k + 1, Fin.cons ⟨y, hl y (List.mem_cons.mpr (Or.inl rfl))⟩ f, ?_⟩
    simp [Fin.sum_univ_succ, List.sum_cons, hf]

theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y : NNReal → Omega → Real)
    (death : Omega → WithTop NNReal)
    (eta d : Real) (Pi : Measure Real) (Phi : Real → Real)
    (hKilled : IsKilledSubordinator P Y death eta)
    (hTriplet : IsKilledLaplaceTriplet eta d Pi Phi)
    (hLaplaceLaw : ∀ (t : NNReal) (theta : Real), 0 ≤ theta →
      (∫ omega, Real.exp (-theta * Y t omega) ∂P) =
        Real.exp (-(t : Real) * (Phi theta - eta)))
    (U : Real → Measure Real)
    (hPotential : IsKilledPotentialFamily P Y death U) :
  (∀ h : Real, 0 < h → ∀ a b : Real, 0 < a → a ≤ b →
      (∀ z ∈ Set.Icc a b, ∀ n : Int, z ≠ (n : Real) * h) →
      ∀ δ : Real,
        Set.Countable {t : Real | t ∈ Set.Ioc (0 : Real) δ ∧
          P {omega : Omega | (Real.toNNReal t : WithTop NNReal) < death omega ∧
            Y (Real.toNNReal t) omega ∈ {z : Real | ∃ y ∈ Set.Icc a b, z = d * t + y} ∧
            Y (Real.toNNReal t) omega ∈ {z : Real | ∃ n : Int, z = (n : Real) * h}} ≠ 0})
 := by
  intro h hh a b ha hab hdisj δ
  -- Atom extraction at a bad time: some lattice point `x = n * h` with
  -- `x - d * t ∈ Icc a b` is an atom of the marginal at time `toNNReal t`.
  have extract : ∀ t : Real,
      P {omega : Omega | (Real.toNNReal t : WithTop NNReal) < death omega ∧
          Y (Real.toNNReal t) omega ∈ {z : Real | ∃ y ∈ Set.Icc a b, z = d * t + y} ∧
          Y (Real.toNNReal t) omega ∈ {z : Real | ∃ n : Int, z = (n : Real) * h}} ≠ 0 →
      ∃ (n : Int) (x : Real), x = (n : Real) * h ∧ x - d * t ∈ Set.Icc a b ∧
        P {omega : Omega | Y (Real.toNNReal t) omega = x} ≠ 0 := by
    intro t hne
    set S : Set Real := {z : Real | (∃ y ∈ Set.Icc a b, z = d * t + y) ∧
      ∃ n : Int, z = (n : Real) * h} with hSdef
    have hsub : {omega : Omega | (Real.toNNReal t : WithTop NNReal) < death omega ∧
          Y (Real.toNNReal t) omega ∈ {z : Real | ∃ y ∈ Set.Icc a b, z = d * t + y} ∧
          Y (Real.toNNReal t) omega ∈ {z : Real | ∃ n : Int, z = (n : Real) * h}}
        ⊆ Y (Real.toNNReal t) ⁻¹' S := fun ω hω => ⟨hω.2.1, hω.2.2⟩
    have hne' : P (Y (Real.toNNReal t) ⁻¹' S) ≠ 0 :=
      fun h0 => hne (measure_mono_null hsub h0)
    have hScount : S.Countable := by
      refine (Set.countable_range (fun n : Int => (n : Real) * h)).mono ?_
      intro z hz
      obtain ⟨n, hn⟩ := hz.2
      exact ⟨n, hn.symm⟩
    obtain ⟨x, hxS, hxatom⟩ := exists_atom_of_measure_preimage_ne_zero P
      (Y (Real.toNNReal t)) S hScount hne'
    obtain ⟨⟨y, hy, hyx⟩, ⟨n, hn⟩⟩ := hxS
    have hpre : Y (Real.toNNReal t) ⁻¹' {x} = {omega : Omega | Y (Real.toNNReal t) omega = x} := by
      ext ω
      simp
    refine ⟨n, x, hn, ?_, ?_⟩
    · -- x - d * t = y ∈ Icc a b
      have : x - d * t = y := by rw [hyx]; ring
      rwa [this]
    · rwa [hpre] at hxatom
  by_cases hd : d = 0
  · -- Zero drift: the chunk is `[a,b]` itself, disjoint from the lattice,
    -- so the bad event is empty.
    refine Set.countable_empty.mono ?_
    intro t ht
    exfalso
    apply ht.2
    apply measure_mono_null _ measure_empty
    intro ω hω
    obtain ⟨y, hy, hyx⟩ := hω.2.1
    obtain ⟨n, hn⟩ := hω.2.2
    exfalso
    apply hdisj y hy n
    have h1 : (n : Real) * h = y := by
      rw [← hn, hyx, hd]; ring
    exact h1.symm
  by_cases hinf : Pi (Set.Ioi (0 : Real)) = ⊤
  · -- Infinite activity: the marginal has no atoms at all (child 6cd6b07c),
    -- contradicting atom extraction.
    refine Set.countable_empty.mono ?_
    intro t ht
    exfalso
    obtain ⟨n, x, hxn, hs, hAtom⟩ := extract t ht.2
    exact hAtom (Kyprianou.Ch05.killedSubordinator_fixedTime_noAtoms_of_infiniteActivity
      P Y death eta d Pi Phi hKilled hTriplet hLaplaceLaw U hPotential hinf
      (Real.toNNReal t) (Real.toNNReal_pos.mpr ht.1.1) x)
  · -- Finite activity: atom classification (Child B) plus counting.
    have hfin : Pi (Set.Ioi (0 : Real)) < ⊤ := lt_top_iff_ne_top.mpr hinf
    have hPiUniv : Pi Set.univ < ⊤ := by
      have h1 : Pi (Set.Iic (0 : Real)) = 0 := hTriplet.2.2.1
      have hunion : (Set.univ : Set Real) = Set.Iic (0 : Real) ∪ Set.Ioi (0 : Real) :=
        Set.Iic_union_Ioi.symm
      rw [hunion]
      calc Pi (Set.Iic (0 : Real) ∪ Set.Ioi (0 : Real))
          ≤ Pi (Set.Iic (0 : Real)) + Pi (Set.Ioi (0 : Real)) := measure_union_le _ _
        _ = Pi (Set.Ioi (0 : Real)) := by rw [h1, zero_add]
        _ < ⊤ := hfin
    haveI : IsFiniteMeasure Pi := ⟨hPiUniv⟩
    have hA : ({y : Real | Pi {y} ≠ 0}).Countable := PhysMeasureBasis.countable_atoms Pi
    set A : Set Real := {y : Real | Pi {y} ≠ 0} with hAdef
    haveI : Countable A := hA
    set S0 : Set Real := Set.range (fun p : Σ k : ℕ, (Fin k → A) =>
      ∑ i, ((p.2 i : A) : Real)) with hS0def
    have hS0 : S0.Countable := Set.countable_range _
    have hS0Icc : (S0 ∩ Set.Icc a b).Countable := hS0.mono Set.inter_subset_left
    haveI : Countable ↥(S0 ∩ Set.Icc a b) := hS0Icc
    refine (Set.countable_range (fun p : Int × ↥(S0 ∩ Set.Icc a b) =>
      ((p.1 : Real) * h - (p.2 : Real)) / d)).mono ?_
    intro t ht
    obtain ⟨n, x, hxn, hs, hAtom⟩ := extract t ht.2
    obtain ⟨l, hl, hxl⟩ := Kyprianou.Ch05.killedPotential_shiftedChunk_atom_classification
      P Y death eta d Pi Phi hKilled hTriplet hLaplaceLaw U hPotential hfin
      (Real.toNNReal t) x hAtom
    have ht' : ((Real.toNNReal t : NNReal) : Real) = t := Real.coe_toNNReal t ht.1.1.le
    rw [ht'] at hxl
    obtain ⟨k, f, hf⟩ := exists_finsum_subtype l (fun y hy => hl y hy)
    have hs0 : l.sum ∈ S0 := ⟨⟨k, f⟩, hf⟩
    have hsIcc : l.sum ∈ Set.Icc a b := by
      have hsum : l.sum = x - d * t := by rw [hxl]; ring
      rwa [hsum]
    refine ⟨(n, ⟨l.sum, hs0, hsIcc⟩), ?_⟩
    show ((n : Real) * h - l.sum) / d = t
    have hnx : (n : Real) * h = d * t + l.sum := by
      rw [← hxn]; exact hxl
    rw [hnx, add_sub_cancel_right]
    exact mul_div_cancel_left₀ t hd
