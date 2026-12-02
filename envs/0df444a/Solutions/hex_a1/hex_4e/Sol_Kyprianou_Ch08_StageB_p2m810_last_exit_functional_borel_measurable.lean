-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.p2m810_last_exit_functional_borel_measurable
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-01T21:54:04.377162+00:00
-- url     : https://prove2.me/submissions/152ec981-9b6c-47b6-b36d-8d605c47f7b9

import Definitions.hex_2c.hex_fc.Def_Kyprianou_Ch08_BorelRestartLaw

open MeasureTheory ProbabilityTheory Set Filter Topology
open Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal
set_option autoImplicit false

/-!
# The last-exit path functional is Borel measurable for the product topology

This is the round-11 target of the Alpoge wormhole campaign: the hypothesis hFunc that the
published StrongMarkovRestartLaw cannot discharge is discharged here for the Borel
sigma-algebra of the product topology, pathBorelSpace.

The proof has six steps.

1. Level-set characterisation. For c : NNReal, lastNegativeVisit g ≤ c iff for all u > c,
   0 ≤ g u.
2. Closedness. The sublevel set {g | lastNegativeVisit g ≤ c} is an arbitrary intersection of
   the closed sets {g | 0 ≤ g u}, since u ↦ (g ↦ g u) is continuous.
3. Measurability. Closed sets of the path space are measurable for pathBorelSpace.
4. The last-exit time. lastNegativeVisit is Borel measurable into WithTop NNReal, by
   borel_eq_generateFrom_Iic.
5. The discount. discountedAt q is Borel measurable on WithTop NNReal: it is 0 at top and
   exp (-q * toReal τ) elsewhere, and ENNReal.toReal is measurable.
6. Assembly. Composition of measurable maps.

The top-case of step 5 is the reason this file avoids rw/simp on expressions that mix ENNReal
and WithTop NNReal: ENNReal is a def for WithTop NNReal, so the two are definitionally equal
but not syntactically equal at implicit transparency, and the rewrite machinery then refuses to
re-check the target.
-/

/-! ## Step 1 — the level-set characterisation -/

private theorem lastNegativeVisit_le_iff (g : ℝ≥0 → ℝ) (c : ℝ≥0) :
    lastNegativeVisit (fun s (_ : Unit) => g s) () ≤ (c : WithTop ℝ≥0) ↔
      ∀ u : ℝ≥0, c < u → 0 ≤ g u := by
  classical
  set S : Set (WithTop ℝ≥0) :=
    {t : WithTop ℝ≥0 | ∃ u : ℝ≥0, 0 < u ∧ (u : WithTop ℝ≥0) = t ∧ g u < 0} with hSdef
  set A : Set ℝ≥0 := {u : ℝ≥0 | 0 < u ∧ g u < 0} with hAdef
  have hS : sSup S = lastNegativeVisit (fun s (_ : Unit) => g s) () := by rfl
  have hpre : ((fun a : ℝ≥0 => (a : WithTop ℝ≥0)) ⁻¹' S : Set ℝ≥0) = A := by
    ext u
    constructor
    · intro hu
      rw [mem_preimage] at hu
      obtain ⟨t, ht, hv2, hv3⟩ := hu
      have htu : t = u := WithTop.coe_injective hv2
      subst htu
      exact ⟨ht, hv3⟩
    · rintro ⟨ht, hv3⟩
      refine mem_preimage.mpr ?_
      rw [hSdef, Set.mem_ofPred_eq]
      exact ⟨u, ht, rfl, hv3⟩
  have hnotop : ⊤ ∉ S := by
    rintro ⟨u, hu0, hut, hneg⟩
    exact (WithTop.top_ne_coe (a := u)) hut.symm
  constructor
  · intro h u hu
    by_contra hcon
    have hneg : g u < 0 := lt_of_not_ge hcon
    have hu0 : (0 : ℝ≥0) < u := lt_of_le_of_lt bot_le hu
    have hmem : (u : WithTop ℝ≥0) ∈ S := by
      rw [hSdef, Set.mem_ofPred_eq]
      exact ⟨u, hu0, rfl, hneg⟩
    have hle : (u : WithTop ℝ≥0) ≤ sSup S :=
      le_csSup (⟨⊤, fun b _ => le_top⟩) hmem
    have hle' : (u : WithTop ℝ≥0) ≤ (c : WithTop ℝ≥0) := hle.trans h
    have huc : u ≤ c := WithTop.coe_le_coe.1 hle'
    exact absurd huc (not_le_of_gt hu)
  · intro h
    have hs : sSup S ≤ (c : WithTop ℝ≥0) := by
      have hup : ∀ b ∈ A, b ≤ c := by
        intro b hb
        rw [hAdef, Set.mem_ofPred_eq] at hb
        obtain ⟨hb0, hneg⟩ := hb
        have hnlt : ¬ (c < b) := fun hcb => absurd (h b hcb) (not_le_of_gt hneg)
        exact le_of_not_gt hnlt
      have hbdd : BddAbove ((fun a : ℝ≥0 => (a : WithTop ℝ≥0)) ⁻¹' S : Set ℝ≥0) := by
        rw [hpre]
        exact ⟨c, hup⟩
      have hEq : sSup S = ↑(sSup ((fun a : ℝ≥0 => (a : WithTop ℝ≥0)) ⁻¹' S) : ℝ≥0) :=
        WithTop.sSup_eq hnotop hbdd
      rw [hEq, hpre]
      by_cases hne : ((fun a : ℝ≥0 => (a : WithTop ℝ≥0)) ⁻¹' S : Set ℝ≥0) = ∅
      · have hAempty : A = ∅ := hpre.symm.trans hne
        rw [hAempty]
        have hz : sSup (∅ : Set ℝ≥0) = 0 := by simp
        rw [hz]
        exact WithTop.coe_le_coe.2 (bot_le : (0 : ℝ≥0) ≤ c)
      · have hneA : A.Nonempty := by
          rw [← hpre]
          exact Set.nonempty_iff_ne_empty.mpr hne
        have hcs : sSup A ≤ c :=
          csSup_le hneA (fun x hx => hup x (hpre.symm ▸ hx))
        exact WithTop.coe_le_coe.2 hcs
    rw [← hS]
    exact hs

/-! ## Step 2 — the sublevel sets are closed -/

private theorem isClosed_lastNegativeVisit_le (c : ℝ≥0) :
    IsClosed {g : ℝ≥0 → ℝ |
      lastNegativeVisit (fun s (_ : Unit) => g s) () ≤ (c : WithTop ℝ≥0)} := by
  have key : {g : ℝ≥0 → ℝ | lastNegativeVisit (fun s (_ : Unit) => g s) () ≤ (c : WithTop ℝ≥0)}
      = ⋂ u : {u : ℝ≥0 | c < u}, {g : ℝ≥0 → ℝ | 0 ≤ g u.1} := by
    ext g
    constructor
    · intro h
      refine Set.mem_iInter.mpr ?_
      intro u
      exact Set.mem_ofPred_eq.mp ((lastNegativeVisit_le_iff g c).mp h u.1 u.2)
    · intro h
      refine Set.mem_ofPred_eq.mpr ?_
      refine (lastNegativeVisit_le_iff g c).mpr ?_
      intro u hu
      exact Set.mem_ofPred_eq.mp (Set.mem_iInter.mp h ⟨u, hu⟩)
  rw [key]
  refine isClosed_iInter fun u => ?_
  have h2 : {g : ℝ≥0 → ℝ | 0 ≤ g u.1}
      = (fun g : ℝ≥0 → ℝ => g u.1) ⁻¹' Set.Ici (0 : ℝ) := by
    ext g
    simp [Set.mem_preimage, Set.mem_Ici, Set.mem_ofPred_eq]
  rw [h2]
  exact isClosed_Ici.preimage (continuous_apply u.1)

/-! ## Step 3 — closed sets of the path space are measurable for `pathBorelSpace` -/

private theorem measurableSet_isClosed_path {s : Set (ℝ≥0 → ℝ)} (hs : IsClosed s) :
    @MeasurableSet (ℝ≥0 → ℝ) pathBorelSpace s := by
  have hopen : IsOpen sᶜ := hs.isOpen_compl
  have hmem : sᶜ ∈ {t : Set (ℝ≥0 → ℝ) | IsOpen t} := hopen
  have hgen : @MeasurableSet (ℝ≥0 → ℝ)
      (MeasurableSpace.generateFrom {t : Set (ℝ≥0 → ℝ) | IsOpen t}) sᶜ :=
    MeasurableSpace.measurableSet_generateFrom hmem
  have h2 := MeasurableSpace.measurableSet_compl pathBorelSpace sᶜ hgen
  rw [compl_compl] at h2
  exact h2

/-! ## Step 4 — the last-exit time is Borel measurable into `WithTop ℝ≥0` -/

private theorem measurable_lastNegativeVisit :
    @Measurable (ℝ≥0 → ℝ) (WithTop ℝ≥0) pathBorelSpace (borel (WithTop ℝ≥0))
      (fun g : ℝ≥0 → ℝ => lastNegativeVisit (fun s (_ : Unit) => g s) ()) := by
  letI : MeasurableSpace (ℝ≥0 → ℝ) := pathBorelSpace
  rw [borel_eq_generateFrom_Iic]
  refine measurable_generateFrom (s := range Iic) ?_
  intro t ht
  obtain ⟨c, rfl⟩ := ht
  match c with
  | ⊤ =>
      have htop : (fun g : ℝ≥0 → ℝ => lastNegativeVisit (fun s (_ : Unit) => g s) ()) ⁻¹'
          Set.Iic (⊤ : WithTop ℝ≥0) = Set.univ := by
        ext g
        constructor
        · intro _
          exact Set.mem_univ _
        · intro _
          exact Set.mem_preimage.mpr (Set.mem_Iic.mpr le_top)
      rw [htop]
      exact MeasurableSet.univ
  | (v : ℝ≥0) =>
      have hcl : @MeasurableSet (ℝ≥0 → ℝ) pathBorelSpace
          {g : ℝ≥0 → ℝ | lastNegativeVisit (fun s (_ : Unit) => g s) () ≤ (v : WithTop ℝ≥0)} :=
        measurableSet_isClosed_path (isClosed_lastNegativeVisit_le v)
      have heq : (fun g : ℝ≥0 → ℝ => lastNegativeVisit (fun s (_ : Unit) => g s) ()) ⁻¹'
            Set.Iic (v : WithTop ℝ≥0)
          = {g : ℝ≥0 → ℝ | lastNegativeVisit (fun s (_ : Unit) => g s) () ≤ (v : WithTop ℝ≥0)} := by
        ext g
        constructor
        · intro h
          have him : lastNegativeVisit (fun s (_ : Unit) => g s) () ∈ Set.Iic (v : WithTop ℝ≥0) :=
            Set.mem_preimage.mp h
          refine Set.mem_ofPred_eq.mpr ?_
          exact Set.mem_Iic.mp him
        · intro h
          have hb : lastNegativeVisit (fun s (_ : Unit) => g s) () ≤ (v : WithTop ℝ≥0) :=
            Set.mem_ofPred_eq.mp h
          exact Set.mem_preimage.mpr (Set.mem_Iic.mpr hb)
      rw [heq]
      exact hcl

/-! ## Step 5 — the discount is Borel measurable on `WithTop ℝ≥0` -/

private theorem measurable_discountedAt (q : ℝ) :
    @Measurable (WithTop ℝ≥0) ℝ (borel (WithTop ℝ≥0)) (borel ℝ) (discountedAt q) := by
  have htop : @MeasurableSet (WithTop ℝ≥0) (borel (WithTop ℝ≥0))
      ({⊤} : Set (WithTop ℝ≥0)) := by
    have hopen : IsOpen ({⊤} : Set (WithTop ℝ≥0))ᶜ := isClosed_singleton.isOpen_compl
    have hmem : ({⊤} : Set (WithTop ℝ≥0))ᶜ ∈ {t : Set (WithTop ℝ≥0) | IsOpen t} := hopen
    exact (MeasurableSpace.measurableSet_generateFrom
        (s := {t : Set (WithTop ℝ≥0) | IsOpen t}) hmem).of_compl
  have htoReal : @Measurable (WithTop ℝ≥0) ℝ (borel (WithTop ℝ≥0)) (borel ℝ)
      ENNReal.toReal := ENNReal.measurable_toReal
  have hmul : Continuous (fun x : ℝ => -q * x) :=
    (continuous_const : Continuous fun _ : ℝ => -q).mul continuous_id
  have hexp0 : @Measurable ℝ ℝ (borel ℝ) (borel ℝ) (fun x : ℝ => Real.exp (-q * x)) := by
    have h : Measurable (fun x : ℝ => Real.exp (-q * x)) :=
      (Real.continuous_exp.comp hmul).measurable
    exact h
  have hexp : @Measurable (WithTop ℝ≥0) ℝ (borel (WithTop ℝ≥0)) (borel ℝ)
      (fun τ => Real.exp (-q * ENNReal.toReal τ)) := by
    show @Measurable (WithTop ℝ≥0) ℝ (borel (WithTop ℝ≥0)) (borel ℝ)
      (fun τ => Real.exp (-q * ENNReal.toReal τ))
    exact @Measurable.comp (WithTop ℝ≥0) ℝ ℝ (borel (WithTop ℝ≥0)) (borel ℝ) (borel ℝ)
      (fun x : ℝ => Real.exp (-q * x)) (fun τ : WithTop ℝ≥0 => ENNReal.toReal τ)
      hexp0 htoReal
  let D : WithTop ℝ≥0 → ℝ :=
    fun τ => ite (τ = ⊤) 0 (Real.exp (-q * ENNReal.toReal τ))
  have h : (discountedAt q : WithTop ℝ≥0 → ℝ) = D := by
    funext τ
    cases τ with
    | top =>
        have hAB : discountedAt q (⊤ : WithTop ℝ≥0) = (0 : ℝ) := rfl
        have h2 : ite ((⊤ : WithTop ℝ≥0) = (⊤ : WithTop ℝ≥0)) 0
            (Real.exp (-q * ENNReal.toReal (⊤ : WithTop ℝ≥0))) = 0 := if_pos rfl
        exact hAB.trans h2.symm
    | coe t =>
        have hne : ((t : WithTop ℝ≥0)) ≠ (⊤ : WithTop ℝ≥0) := WithTop.coe_ne_top
        have hAB : discountedAt q ((t : WithTop ℝ≥0)) =
            Real.exp (-q * ENNReal.toReal ((t : WithTop ℝ≥0))) := rfl
        have h2 : ite ((t : WithTop ℝ≥0) = (⊤ : WithTop ℝ≥0)) 0
            (Real.exp (-q * ENNReal.toReal ((t : WithTop ℝ≥0)))) =
            Real.exp (-q * ENNReal.toReal ((t : WithTop ℝ≥0))) := if_neg hne
        exact hAB.trans h2.symm
  have hM : Measurable D := by
    show Measurable (fun τ : WithTop ℝ≥0 => ite (τ = ⊤) 0 (Real.exp (-q * ENNReal.toReal τ)))
    exact Measurable.ite (p := fun τ : WithTop ℝ≥0 => τ = ⊤) htop measurable_const hexp
  exact h.symm ▸ hM

/-! ## Step 6 — the round-11 target -/

theorem solution (q : ℝ) :
    LastExitFunctionalBorelMeasurable q := by
  refine fun _ => ?_
  unfold PathBorelMeasurable
  have hL : @Measurable (ℝ≥0 → ℝ) (WithTop ℝ≥0) pathBorelSpace (borel (WithTop ℝ≥0))
      (fun g : ℝ≥0 → ℝ => lastNegativeVisit (fun s (_ : Unit) => g s) ()) :=
    measurable_lastNegativeVisit
  have hD : @Measurable (WithTop ℝ≥0) ℝ (borel (WithTop ℝ≥0)) (borel ℝ) (discountedAt q) :=
    measurable_discountedAt q
  have hcomp : @Measurable (ℝ≥0 → ℝ) ℝ pathBorelSpace (borel ℝ)
      (fun g : ℝ≥0 → ℝ => discountedAt q (lastNegativeVisit (fun s (_ : Unit) => g s) ())) := by
    show @Measurable (ℝ≥0 → ℝ) ℝ pathBorelSpace (borel ℝ)
      (fun g : ℝ≥0 → ℝ => discountedAt q (lastNegativeVisit (fun s (_ : Unit) => g s) ()))
    exact @Measurable.comp (ℝ≥0 → ℝ) (WithTop ℝ≥0) ℝ pathBorelSpace (borel (WithTop ℝ≥0))
      (borel ℝ) (fun τ : WithTop ℝ≥0 => discountedAt q τ)
      (fun g : ℝ≥0 → ℝ => lastNegativeVisit (fun s (_ : Unit) => g s) ()) hD hL
  exact hcomp

