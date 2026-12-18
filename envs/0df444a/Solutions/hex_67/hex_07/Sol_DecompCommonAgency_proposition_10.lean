-- Prove2me | solution 1 for DecompCommonAgency.proposition_10
-- status  : ACCEPTED   (disprove)
-- author  : @Shuze Chen
-- created : 2026-12-18T06:36:18.189857+00:00
-- url     : https://prove2.me/submissions/6bc6b257-6863-4556-ad02-25324288451b

import Definitions.hex_48.hex_4f.Def_DecompCommonAgency_Model
import Definitions.hex_0c.hex_39.Def_DecompCommonAgency_StaticPayoff
import Definitions.hex_50.hex_b2.Def_DecompCommonAgency_HasRightDerivAt
import Definitions.hex_dd.hex_b3.Def_DecompCommonAgency_otherPrincipal
import Definitions.hex_ea.hex_c8.Def_DecompCommonAgency_Bundle
import Definitions.hex_3e.hex_d4.Def_DecompCommonAgency_GeneralModel

open MeasureTheory Set Filter Topology
open scoped BigOperators
open DecompCommonAgency

universe uι uT uO uX uJ

/-- Under the trivial σ-algebra and a Dirac prior, an a.e.-strongly measurable real function
is constant. -/
theorem aesm_bot_dirac_const {X : Type*} [mX : MeasurableSpace X] (hX : mX = ⊥) (a : X)
    (g : X → ℝ) (hg : AEStronglyMeasurable g (Measure.dirac a)) : ∀ x, g x = g a := by
  subst hX
  let _ : MeasurableSpace X := ⊥
  have hh := hg.stronglyMeasurable_mk
  have hgh := hg.ae_eq_mk
  set h := hg.mk g
  have hconst : ∀ x, h x = h a := by
    intro x
    have hm : MeasurableSet (h ⁻¹' {h a}) := hh.measurable (measurableSet_singleton _)
    rcases MeasurableSpace.measurableSet_bot_iff.mp hm with he | hu
    · have : a ∈ h ⁻¹' {h a} := rfl
      rw [he] at this; exact absurd this (notMem_empty _)
    · have : x ∈ h ⁻¹' {h a} := by rw [hu]; trivial
      exact this
  have hnull : ∀ S : Set X, Measure.dirac a S = 0 → S = ∅ := by
    intro S hS
    by_contra hne
    have hne' : S.Nonempty := nonempty_iff_ne_empty.mpr hne
    have hT := measurableSet_toMeasurable (Measure.dirac a) S
    rcases MeasurableSpace.measurableSet_bot_iff.mp hT with he | hu
    · obtain ⟨y, hy⟩ := hne'
      have := subset_toMeasurable (Measure.dirac a) S hy
      rw [he] at this; exact absurd this (notMem_empty _)
    · have h1 := measure_toMeasurable (μ := Measure.dirac a) S
      rw [hu, measure_univ] at h1
      rw [← h1] at hS; exact one_ne_zero hS
  have hall : ∀ x, g x = h x := by
    intro x
    have := hnull _ (ae_iff.mp hgh)
    by_contra hx
    have : x ∈ ({y | ¬ g y = h y} : Set X) := hx
    rw [‹{y | ¬ g y = h y} = ∅›] at this
    exact this
  intro x
  rw [hall x, hall a, hconst x]

/-- The support of a Dirac mass on a discrete space with measurable singletons. -/
theorem support_dirac_discrete {P : Type*} [TopologicalSpace P] [DiscreteTopology P]
    [MeasurableSpace P] [MeasurableSingletonClass P] (o : P) :
    (Measure.dirac o).support = {o} := by
  ext x
  rw [Measure.mem_support_iff_forall, mem_singleton_iff]
  constructor
  · intro hx
    by_contra hne
    have := hx {x} (isOpen_discrete _ |>.mem_nhds rfl)
    rw [Measure.dirac_apply, indicator_of_notMem (by simpa [eq_comm] using hne)] at this
    exact lt_irrefl _ this
  · rintro rfl U hU
    rw [Measure.dirac_apply_of_mem (mem_of_mem_nhds hU)]
    exact zero_lt_one

/-- Two-point type space `Bool`, with the discrete topology and the **trivial** σ-algebra. -/
def BT : Type uT := ULift.{uT} Bool
instance : TopologicalSpace BT.{uT} := ⊥
instance : MeasurableSpace BT.{uT} := ⊥
instance : Finite BT.{uT} := inferInstanceAs (Finite (ULift Bool))

/-- Two-point outcome space `Bool`, discrete topology, discrete σ-algebra. -/
def BO : Type uO := ULift.{uO} Bool
instance : TopologicalSpace BO.{uO} := ⊥
instance : DiscreteTopology BO.{uO} := ⟨rfl⟩
instance : MeasurableSpace BO.{uO} := ⊤
instance : MeasurableSingletonClass BO.{uO} := ⟨fun _ => trivial⟩
instance : Finite BO.{uO} := inferInstanceAs (Finite (ULift Bool))
instance : DecidableEq BO.{uO} := inferInstanceAs (DecidableEq (ULift Bool))

def BT.b (t : BT.{uT}) : Bool := ULift.down t
def BT.mk (b : Bool) : BT.{uT} := ULift.up b
@[simp] theorem BT.b_mk (b : Bool) : (BT.mk.{uT} b).b = b := rfl
instance : Nonempty BT.{uT} := ⟨BT.mk true⟩
instance : Nonempty BO.{uO} := ⟨ULift.up true⟩
def BO.mk (b : Bool) : BO.{uO} := ULift.up b
def BO.b (o : BO.{uO}) : Bool := ULift.down o
@[simp] theorem BO.b_mk (b : Bool) : (BO.mk.{uO} b).b = b := rfl
theorem BO.ext' {x y : BO.{uO}} (h : x.b = y.b) : x = y := ULift.ext _ _ h

open Classical in
/-- The agent's choice: her own type if offered, otherwise the other outcome. -/
noncomputable def choice (M : MenuProfile PUnit.{uι+1} (fun _ => BO.{uO})) (t : BT.{uT}) :
    BO.{uO} :=
  if BO.mk t.b ∈ (M PUnit.unit).carrier then BO.mk t.b else BO.mk (!t.b)

theorem choice_mem (M : MenuProfile PUnit.{uι+1} (fun _ => BO.{uO})) (t : BT.{uT}) :
    choice M t ∈ (M PUnit.unit).carrier := by
  unfold choice
  split_ifs with h
  · exact h
  · obtain ⟨x, hx⟩ := (M PUnit.unit).nonempty
    have : x = BO.mk (!t.b) := by
      have hne : x ≠ BO.mk t.b := fun he => h (he ▸ hx)
      have hxb : x.b ≠ t.b := fun e => hne (BO.ext' (by rw [BO.b_mk]; exact e))
      apply BO.ext'
      rw [BO.b_mk]
      revert hxb
      cases x.b <;> cases t.b <;> simp
    exact this ▸ hx


theorem choice_of_mem (M : MenuProfile PUnit.{uι+1} (fun _ => BO.{uO})) (t : BT.{uT})
    (h : BO.mk t.b ∈ (M PUnit.unit).carrier) : choice M t = BO.mk t.b := by
  unfold choice; rw [if_pos h]

theorem choice_of_not_mem (M : MenuProfile PUnit.{uι+1} (fun _ => BO.{uO})) (t : BT.{uT})
    (h : BO.mk t.b ∉ (M PUnit.unit).carrier) : choice M t = BO.mk (!t.b) := by
  unfold choice; rw [if_neg h]

/-- The counterexample model. -/
noncomputable def Gex : GeneralModel PUnit.{uι+1} BT.{uT} (fun _ => BO.{uO}) where
  prior := Measure.dirac (BT.mk true)
  prior_probability := inferInstance
  type_nonempty := inferInstance
  type_compact := Set.finite_univ.isCompact
  outcome_nonempty := fun _ => inferInstance
  outcome_compact := fun _ => Set.finite_univ.isCompact
  agentUtility := fun o t => if (o PUnit.unit).b = t.b then 1 else 0
  principalUtility := fun _ o t => if (o PUnit.unit).b then 0 else (if t.b then 2 else 1)

/-- The agent strategy: a Dirac mass at the choice. -/
noncomputable def σex : AgentStrategy PUnit.{uι+1} BT.{uT} (fun _ => BO.{uO}) :=
  fun M t => Measure.dirac (fun _ => choice M t)

/-- The proposed direct mechanism: always outcome `true`. -/
def φex : (i : PUnit.{uι+1}) → BT.{uT} → BO.{uO} := fun _ _ => BO.mk true

/-- The realized principal payoff at a menu profile and a type. -/
noncomputable def payEx (M : MenuProfile PUnit.{uι+1} (fun _ => BO.{uO})) (t : BT.{uT}) : ℝ :=
  if (choice M t).b then 0 else (if t.b then 2 else 1)

theorem payoffAt_eq (M : MenuProfile PUnit.{uι+1} (fun _ => BO.{uO})) (t : BT.{uT}) :
    generalPayoffAt Gex.{uι, uT, uO} σex M PUnit.unit t = payEx M t := by
  unfold generalPayoffAt σex
  rw [integral_dirac]
  rfl

theorem integrable_inner (M : MenuProfile PUnit.{uι+1} (fun _ => BO.{uO})) (t : BT.{uT}) :
    Integrable (fun o => Gex.{uι, uT, uO}.principalUtility PUnit.unit o t) (σex M t) :=
  integrable_dirac (by simp [enorm_lt_top])

theorem payEx_const (M : MenuProfile PUnit.{uι+1} (fun _ => BO.{uO}))
    (h : GeneralPayoffIntegrable Gex.{uι, uT, uO} σex M PUnit.unit) :
    ∀ x : BT.{uT}, payEx M x = payEx M (BT.mk.{uT} true) := by
  have hi := h.2.aestronglyMeasurable
  have := aesm_bot_dirac_const (X := BT.{uT}) rfl (BT.mk.{uT} true) _ hi
  intro x
  have h1 := this x
  rwa [payoffAt_eq, payoffAt_eq] at h1

theorem value_eq (M : MenuProfile PUnit.{uι+1} (fun _ => BO.{uO}))
    (h : GeneralPayoffIntegrable Gex.{uι, uT, uO} σex M PUnit.unit) :
    generalValue Gex.{uι, uT, uO} σex M PUnit.unit = payEx M (BT.mk.{uT} true) := by
  unfold generalValue
  have : (fun t => generalPayoffAt Gex.{uι, uT, uO} σex M PUnit.unit t) =
      fun _ => payEx M (BT.mk.{uT} true) := by
    funext t; rw [payoffAt_eq, payEx_const M h t]
  rw [this, integral_const]
  simp [Gex]

/-- If the realized payoff does not depend on the type, it is at most `0` at type `true`. -/
theorem payEx_true_le (M : MenuProfile PUnit.{uι+1} (fun _ => BO.{uO}))
    (hc : payEx M (BT.mk.{uT} false) = payEx M (BT.mk.{uT} true)) : payEx M (BT.mk.{uT} true) ≤ 0 := by
  by_cases h : BO.mk (BT.mk.{uT} true).b ∈ (M PUnit.unit).carrier
  · unfold payEx; rw [choice_of_mem M _ h]; simp
  · exfalso
    have h' : BO.mk (BT.mk.{uT} false).b ∈ (M PUnit.unit).carrier := by
      have := choice_mem M (BT.mk.{uT} true)
      rw [choice_of_not_mem M _ h] at this
      simpa using this
    unfold payEx at hc
    rw [choice_of_mem M _ h', choice_of_not_mem M _ h] at hc
    simp at hc

theorem support_σex (M : MenuProfile PUnit.{uι+1} (fun _ => BO.{uO})) (t : BT.{uT}) :
    (σex M t).support = {fun _ => choice M t} :=
  support_dirac_discrete _

theorem prof_ext {o o' : (i : PUnit.{uι+1}) → BO.{uO}} (h : o PUnit.unit = o' PUnit.unit) :
    o = o' := by
  funext i; cases i; exact h

theorem hoptimal_ex : GeneralAgentOptimal Gex.{uι, uT, uO} σex := by
  intro M t
  refine ⟨by simp [σex], ?_, ?_⟩
  · rw [support_σex]; exact singleton_nonempty _
  · intro o ho
    rw [support_σex, mem_singleton_iff] at ho
    subst ho
    refine ⟨fun i => by cases i; exact choice_mem M t, ?_⟩
    intro o' ho'
    have hmem := ho' PUnit.unit
    simp only [Gex]
    by_cases h : BO.mk t.b ∈ (M PUnit.unit).carrier
    · rw [choice_of_mem M t h]; simp only [BO.b_mk, if_true]
      split_ifs <;> norm_num
    · rw [choice_of_not_mem M t h]
      have hne : (o' PUnit.unit).b ≠ t.b := by
        intro e
        apply h
        have : o' PUnit.unit = BO.mk t.b := BO.ext' (by rw [BO.b_mk]; exact e)
        exact this ▸ hmem
      rw [if_neg hne]
      split_ifs <;> norm_num

theorem iia1_ex : IIA1 (σex.{uι, uT, uO}) := by
  intro t M M' hle hsupp
  unfold σex
  congr 1
  have hc : choice M t ∈ (M' PUnit.unit).carrier := by
    have : (fun _ => choice M t) ∈ (σex M t).support := by
      rw [support_σex]; exact mem_singleton _
    exact hsupp this PUnit.unit
  funext i
  by_cases h' : BO.mk t.b ∈ (M' PUnit.unit).carrier
  · rw [choice_of_mem M' t h', choice_of_mem M t (hle PUnit.unit h')]
  · rw [choice_of_not_mem M' t h']
    by_cases h : BO.mk t.b ∈ (M PUnit.unit).carrier
    · rw [choice_of_mem M t h] at hc; exact absurd hc h'
    · rw [choice_of_not_mem M t h]

theorem indirect_ex (M : MenuProfile PUnit.{uι+1} (fun _ => BO.{uO})) (oi : BO.{uO})
    (t : BT.{uT}) :
    IsGeneralIndirectValue Gex.{uι, uT, uO} M PUnit.unit oi t
      (Gex.{uι, uT, uO}.agentUtility (fun _ => oi) t) := by
  refine ⟨fun _ => oi, ⟨rfl, fun j hj => absurd (Subsingleton.elim j _) hj⟩, rfl, ?_⟩
  intro o' ho'
  have : o' = fun _ => oi := prof_ext ho'.1
  subst this; exact le_rfl

/-- A menu whose only item is `true` makes the agent choose `true` at every type. -/
theorem choice_of_true_menu (M : MenuProfile PUnit.{uι+1} (fun _ => BO.{uO}))
    (hM : (M PUnit.unit).carrier = {BO.mk true}) (t : BT.{uT}) : (choice M t).b = true := by
  have := choice_mem M t
  rw [hM, mem_singleton_iff] at this
  rw [this]; rfl

theorem p3_ex : P3Optimal Gex.{uι, uT, uO} σex φex PUnit.unit (φex PUnit.unit) := by
  have hown : ((replaceMenu (rangeProfile Gex.{uι, uT, uO}.type_nonempty φex) PUnit.unit
      (rangeMenu Gex.{uι, uT, uO}.type_nonempty (φex PUnit.unit))) PUnit.unit).carrier =
      {BO.mk true} := by
    simp only [replaceMenu, Function.update_self, rangeMenu]
    exact range_const
  have hpay0 : ∀ t, payEx (replaceMenu (rangeProfile Gex.{uι, uT, uO}.type_nonempty φex)
      PUnit.unit (rangeMenu Gex.{uι, uT, uO}.type_nonempty (φex PUnit.unit))) t = 0 := by
    intro t; unfold payEx; rw [choice_of_true_menu _ hown t]; simp
  have hint : GeneralPayoffIntegrable Gex.{uι, uT, uO} σex
      (replaceMenu (rangeProfile Gex.{uι, uT, uO}.type_nonempty φex) PUnit.unit
        (rangeMenu Gex.{uι, uT, uO}.type_nonempty (φex PUnit.unit))) PUnit.unit := by
    refine ⟨fun t => integrable_inner _ t, ?_⟩
    have : (fun t => generalPayoffAt Gex.{uι, uT, uO} σex
        (replaceMenu (rangeProfile Gex.{uι, uT, uO}.type_nonempty φex) PUnit.unit
          (rangeMenu Gex.{uι, uT, uO}.type_nonempty (φex PUnit.unit))) PUnit.unit t) =
        fun _ => 0 := by
      funext t; rw [payoffAt_eq, hpay0]
    rw [this]; exact integrable_zero _ _ _
  refine ⟨?_, hint, ?_⟩
  · intro t t'
    exact ⟨_, _, indirect_ex _ _ t, indirect_ex _ _ t, le_rfl⟩
  · intro ψ _ hψ
    rw [value_eq _ hψ, value_eq _ hint, hpay0]
    exact payEx_true_le _ (payEx_const _ hψ _)

theorem not_pbe_ex :
    ¬ IsGeneralPBE Gex.{uι, uT, uO} (rangeProfile Gex.{uι, uT, uO}.type_nonempty φex) σex := by
  intro h
  obtain ⟨-, hint, -⟩ := h.2 PUnit.unit ⟨Set.univ, Set.univ_nonempty⟩
  have hc := payEx_const _ hint (BT.mk.{uT} false)
  unfold payEx at hc
  rw [choice_of_mem _ _ (by simp [replaceMenu]), choice_of_mem _ _ (by simp [replaceMenu])] at hc
  simp at hc

theorem solution : ¬ (∀ {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {T : Type} {O : ι → Type}
    [TopologicalSpace T] [MeasurableSpace T]
    [(i : ι) → TopologicalSpace (O i)] [(i : ι) → MeasurableSpace (O i)]
    (G : GeneralModel ι T O) (σ : AgentStrategy ι T O)
    (φstar : (i : ι) → T → O i)
    (hoptimal : GeneralAgentOptimal G σ),
    ((IsPureAgentStrategy σ → IIA1 σ → (∀ i, P3Optimal G σ φstar i (φstar i)) →
      IsGeneralPBE G (rangeProfile G.type_nonempty φstar) σ) ∧
     (IIA2 σ → (∀ i, P3PrimeOptimal G σ φstar i) → MEN G σ φstar →
      IsGeneralPBE G (rangeProfile G.type_nonempty φstar) σ))) := by
  intro h
  have h1 := (h Gex.{0, 0, 0} σex φex hoptimal_ex).1
  exact not_pbe_ex (h1 (fun M t => ⟨_, rfl⟩) iia1_ex (fun i => by cases i; exact p3_ex))
