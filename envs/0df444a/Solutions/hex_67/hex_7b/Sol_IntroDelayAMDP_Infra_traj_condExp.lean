-- Prove2me | solution 1 for IntroDelayAMDP.Infra.traj_condExp
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T15:08:28.749003+00:00
-- url     : https://prove2.me/submissions/76833642-979f-45fd-86d1-3ec8e193fe6f

import Mathlib
import Definitions.hex_87.hex_17.Def_IntroDelayAMDP_LayeredSpace
import Definitions.hex_09.hex_c0.Def_IntroDelayAMDP_IsTransition
import Definitions.hex_c3.hex_c8.Def_IntroDelayAMDP_tapeFilt
import Definitions.hex_b6.hex_cb.Def_IntroDelayAMDP_runState
import Definitions.hex_ae.hex_8f.Def_IntroDelayAMDP_alg1Traj
import Definitions.hex_ca.hex_a0.Def_IntroDelayAMDP_tapeMeasure
import Definitions.hex_d0.hex_43.Def_IntroDelayAMDP_trajProb
import Definitions.hex_a7.hex_7f.Def_IntroDelayAMDP_alg1Policy

open MeasureTheory

namespace IntroDelayAMDP.TapeAux

/-- A map with countable range whose fibres are measurable. -/
def Disc {Ω X : Type*} (m : MeasurableSpace Ω) (F : Ω → X) : Prop :=
  (Set.range F).Countable ∧ ∀ x, MeasurableSet[m] (F ⁻¹' {x})

lemma disc_const {Ω X : Type*} (m : MeasurableSpace Ω) (x : X) : Disc m (fun _ : Ω => x) := by
  refine ⟨(Set.countable_singleton x).mono (by rintro _ ⟨_, rfl⟩; rfl), fun y => ?_⟩
  by_cases h : x = y
  · subst h
    have : (fun _ : Ω => x) ⁻¹' {x} = Set.univ := by ext; simp
    rw [this]; exact @MeasurableSet.univ _ m
  · have : (fun _ : Ω => x) ⁻¹' {y} = ∅ := by ext; simp [h]
    rw [this]; exact @MeasurableSet.empty _ m

lemma disc_bind {Ω X Y : Type*} {m : MeasurableSpace Ω} {F : Ω → X} (hF : Disc m F)
    {Ψ : X → Ω → Y} (hΨ : ∀ x, Disc m (Ψ x)) : Disc m (fun ω => Ψ (F ω) ω) := by
  constructor
  · apply (hF.1.biUnion (fun x _ => (hΨ x).1)).mono
    rintro _ ⟨ω, rfl⟩
    exact Set.mem_biUnion (x := F ω) ⟨ω, rfl⟩ ⟨ω, rfl⟩
  · intro y
    have : (fun ω => Ψ (F ω) ω) ⁻¹' {y} = ⋃ x ∈ Set.range F, (F ⁻¹' {x} ∩ Ψ x ⁻¹' {y}) := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_inter_iff,
        Set.mem_range, exists_prop]
      constructor
      · intro h; exact ⟨F ω, ⟨ω, rfl⟩, rfl, h⟩
      · rintro ⟨x, _, h1, h2⟩; subst h1; exact h2
    rw [this]
    exact MeasurableSet.biUnion hF.1 (fun x _ => (hF.2 x).inter ((hΨ x).2 y))

lemma disc_comp {Ω X Y : Type*} {m : MeasurableSpace Ω} {F : Ω → X} (hF : Disc m F)
    (g : X → Y) : Disc m (fun ω => g (F ω)) :=
  disc_bind hF (fun x => disc_const m (g x))

lemma disc_mono {Ω X : Type*} {m m' : MeasurableSpace Ω} (h : m ≤ m') {F : Ω → X}
    (hF : Disc m F) : Disc m' F :=
  ⟨hF.1, fun x => h _ (hF.2 x)⟩

lemma disc_of_fibers {Ω X : Type*} [Countable X] {m : MeasurableSpace Ω} {F : Ω → X}
    (h : ∀ x, MeasurableSet[m] (F ⁻¹' {x})) : Disc m F :=
  ⟨Set.to_countable _, h⟩

lemma disc_pi {Ω ι : Type*} [Fintype ι] {X : ι → Type*} {m : MeasurableSpace Ω}
    {F : Ω → ∀ i, X i} (h : ∀ i, Disc m (fun ω => F ω i)) : Disc m F := by
  constructor
  · apply (Set.countable_pi (fun i => (h i).1)).mono
    rintro _ ⟨ω, rfl⟩ i
    exact ⟨ω, rfl⟩
  · intro x
    have : F ⁻¹' {x} = ⋂ i, (fun ω => F ω i) ⁻¹' {x i} := by
      ext ω; simp [funext_iff]
    rw [this]; exact MeasurableSet.iInter (fun i => (h i).2 (x i))

lemma disc_factor {Ω X Y : Type*} [Nonempty Ω] {m : MeasurableSpace Ω} {Z : Ω → X} {G : Ω → Y}
    (hZ : Disc m Z) (hG : ∀ ω ω', Z ω = Z ω' → G ω = G ω') : Disc m G := by
  have : G = fun ω => (fun z => G (Classical.epsilon (fun ω' => Z ω' = z))) (Z ω) := by
    funext ω
    exact hG _ _ (Classical.epsilon_spec (p := fun ω' => Z ω' = Z ω) ⟨ω, rfl⟩).symm
  rw [this]; exact disc_comp hZ (fun z => G (Classical.epsilon (fun ω' => Z ω' = z)))

lemma disc_measurable {Ω X : Type*} {m : MeasurableSpace Ω} {F : Ω → X} (hF : Disc m F)
    (g : X → ℝ) : Measurable[m] (fun ω => g (F ω)) := by
  intro B _
  have : (fun ω => g (F ω)) ⁻¹' B = ⋃ x ∈ Set.range F ∩ (g ⁻¹' B), F ⁻¹' {x} := by
    ext ω; simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_range,
      Set.mem_singleton_iff, exists_prop]
    constructor
    · intro h; exact ⟨F ω, ⟨⟨ω, rfl⟩, h⟩, rfl⟩
    · rintro ⟨x, ⟨_, hx⟩, rfl⟩; exact hx
  rw [this]
  exact MeasurableSet.biUnion (hF.1.mono Set.inter_subset_left) (fun x _ => hF.2 x)

/-- the preimage of a measurable set under a measurable real map, with countable target. -/
lemma disc_of_real {Ω X : Type*} [Countable X] {m : MeasurableSpace Ω} {r : Ω → ℝ}
    (hr : Measurable[m] r) (g : ℝ → X) (hg : ∀ x, MeasurableSet (g ⁻¹' {x})) :
    Disc m (fun ω => g (r ω)) :=
  disc_of_fibers (fun x => hr (hg x))

lemma choose_eq_of_pred_eq {α : Type*} {p q : α → Prop} (hpq : p = q) (hp : ∃ x, p x)
    (hq : ∃ x, q x) : Classical.choose hp = Classical.choose hq := by
  subst hpq; rfl

open Classical in
lemma sampleCat_measurableSet {X : Type} [Fintype X] (d : X) (q : X → ℝ) (x : X) :
    MeasurableSet {u : ℝ | sampleCat d q u = x} := by
  set n := Fintype.card X
  let R : ℝ → Fin n → Prop := fun u j =>
    (∑ i ∈ Finset.univ.filter (fun i : Fin n => (i : ℕ) < j), q ((Fintype.equivFin X).symm i)) ≤ u ∧
      u < ∑ i ∈ Finset.univ.filter (fun i : Fin n => (i : ℕ) < (j : ℕ) + 1),
        q ((Fintype.equivFin X).symm i)
  let W : Finset (Fin n) → X := fun S =>
    if h : ∃ j, j ∈ S then (Fintype.equivFin X).symm (Classical.choose h) else d
  have key : ∀ u, sampleCat d q u = W (Finset.univ.filter (R u)) := by
    intro u
    unfold sampleCat
    simp only [W]
    by_cases h : ∃ j, R u j
    · have h' : ∃ j, j ∈ Finset.univ.filter (R u) := by simpa using h
      rw [dif_pos h, dif_pos h']
      congr 1
      apply choose_eq_of_pred_eq
      funext j; apply propext
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact Iff.rfl
    · have h' : ¬ ∃ j, j ∈ Finset.univ.filter (R u) := by simpa using h
      rw [dif_neg h, dif_neg h']
  have hF : Disc (borel ℝ) (fun u => Finset.univ.filter (R u)) := by
    apply disc_of_fibers
    intro S
    have : (fun u => Finset.univ.filter (R u)) ⁻¹' {S} =
        ⋂ j : Fin n, {u | R u j ↔ j ∈ S} := by
      ext u; simp [Finset.ext_iff]
    rw [this]
    refine MeasurableSet.iInter (fun j => ?_)
    have hRm : MeasurableSet {u | R u j} :=
      (measurableSet_Ici).inter (measurableSet_Iio)
    by_cases hj : j ∈ S
    · have e : {u | R u j ↔ j ∈ S} = {u | R u j} := by ext; simp [hj]
      rw [e]; exact hRm
    · have e : {u | R u j ↔ j ∈ S} = {u | R u j}ᶜ := by ext; simp [hj]
      rw [e]; exact hRm.compl
  have := (disc_comp hF W).2 x
  have e : {u : ℝ | sampleCat d q u = x} = (fun u => W (Finset.univ.filter (R u))) ⁻¹' {x} := by
    ext u; simp [key u]
  rw [e]; exact this


lemma disc_decide_lt {Ω : Type*} {m : MeasurableSpace Ω} {r : Ω → ℝ} (hr : Measurable[m] r)
    (c : ℝ) : Disc m (fun ω => decide (r ω < c)) := by
  apply disc_of_fibers
  intro b
  cases b
  · have : (fun ω => decide (r ω < c)) ⁻¹' {false} = (r ⁻¹' Set.Iio c)ᶜ := by ext; simp
    rw [this]; exact (hr measurableSet_Iio).compl
  · have : (fun ω => decide (r ω < c)) ⁻¹' {true} = r ⁻¹' Set.Iio c := by ext; simp
    rw [this]; exact hr measurableSet_Iio

set_option linter.unusedSectionVars false
variable {St A : Type} [Fintype St] [DecidableEq St] [Fintype A] {H K : ℕ}

lemma coord_meas (κ : ℕ) (c : Coord St A K H) (hc : coordEpisode c < κ) :
    Measurable[tapeFilt St A K H κ] (fun ω : Tape St A K H => ((ω c : unitInterval) : ℝ)) := by
  have h1 : Measurable[MeasurableSpace.comap (fun ω : Tape St A K H => ω c) inferInstance]
      (fun ω : Tape St A K H => ω c) := comap_measurable _
  have h2 : MeasurableSpace.comap (fun ω : Tape St A K H => ω c) inferInstance ≤
      tapeFilt St A K H κ := by
    unfold tapeFilt
    exact le_iSup₂ (f := fun (c : Coord St A K H) (_ : coordEpisode c < κ) =>
      MeasurableSpace.comap (fun ω : Tape St A K H => ω c) inferInstance) c hc
  exact measurable_subtype_coe.comp (h1.mono h2 le_rfl)

lemma act_meas (κ h : ℕ) :
    Measurable[tapeFilt St A K H (κ + 1)] (fun ω : Tape St A K H => (coins ω κ).act h) := by
  by_cases hk : κ < K ∧ h < H
  · simp only [coins, dif_pos hk]
    exact coord_meas _ _ (by simp [coordEpisode])
  · simp only [coins, dif_neg hk]; exact measurable_const

lemma nxt_meas (κ h : ℕ) :
    Measurable[tapeFilt St A K H (κ + 1)] (fun ω : Tape St A K H => (coins ω κ).nxt h) := by
  by_cases hk : κ < K ∧ h < H
  · simp only [coins, dif_pos hk]
    exact coord_meas _ _ (by simp [coordEpisode])
  · simp only [coins, dif_neg hk]; exact measurable_const

lemma acc_meas (κ k : ℕ) (s : St) (a : A) :
    Measurable[tapeFilt St A K H (κ + 1)] (fun ω : Tape St A K H => (coins ω κ).acc k s a) := by
  by_cases hk : k < K ∧ κ < K
  · simp only [coins, dif_pos hk]
    exact coord_meas _ _ (by simp [coordEpisode])
  · simp only [coins, dif_neg hk]; exact measurable_const

lemma stop_meas (κ k : ℕ) (s : St) (a : A) :
    Measurable[tapeFilt St A K H (κ + 1)] (fun ω : Tape St A K H => (coins ω κ).stop k s a) := by
  by_cases hk : k < K ∧ κ < K
  · simp only [coins, dif_pos hk]
    exact coord_meas _ _ (by simp [coordEpisode])
  · simp only [coins, dif_neg hk]; exact measurable_const

lemma states_disc {Ω : Type*} {m : MeasurableSpace Ω} (L : LayeredSpace St H)
    (P : St → A → St → ℝ) (π : St → A → ℝ) (act nxt : Ω → ℕ → ℝ)
    (hact : ∀ i, Measurable[m] (fun ω => act ω i)) (hnxt : ∀ i, Measurable[m] (fun ω => nxt ω i))
    (a0 : A) : ∀ i, Disc m (fun ω => sampleStates L P π (act ω) (nxt ω) a0 i)
  | 0 => by simp only [sampleStates]; exact disc_const _ _
  | i + 1 => by
    simp only [sampleStates]
    refine disc_bind (F := fun ω => sampleStates L P π (act ω) (nxt ω) a0 i)
      (states_disc L P π act nxt hact hnxt a0 i)
      (Ψ := fun s ω => sampleCat s (P s (sampleCat a0 (π s) (act ω i))) (nxt ω i)) (fun s => ?_)
    exact disc_bind (F := fun ω => sampleCat a0 (π s) (act ω i))
      (disc_of_real (hact i) _ (fun x => sampleCat_measurableSet _ _ _))
      (Ψ := fun a ω => sampleCat s (P s a) (nxt ω i))
      (fun a => disc_of_real (hnxt i) _ (fun x => sampleCat_measurableSet _ _ _))

lemma traj_disc {Ω : Type*} {m : MeasurableSpace Ω} (L : LayeredSpace St H)
    (P : St → A → St → ℝ) (π : St → A → ℝ) (act nxt : Ω → ℕ → ℝ)
    (hact : ∀ i, Measurable[m] (fun ω => act ω i)) (hnxt : ∀ i, Measurable[m] (fun ω => nxt ω i))
    (a0 : A) (i : ℕ) : Disc m (fun ω => sampleTraj L P π (act ω) (nxt ω) a0 i) := by
  simp only [sampleTraj]
  exact disc_bind (F := fun ω => sampleStates L P π (act ω) (nxt ω) a0 i)
    (states_disc L P π act nxt hact hnxt a0 i)
    (Ψ := fun s ω => (s, sampleCat a0 (π s) (act ω i)))
    (fun s => disc_comp (disc_of_real (hact i) _ (fun x => sampleCat_measurableSet _ _ _)) _)

lemma sampleTraj_tail (L : LayeredSpace St H) (P : St → A → St → ℝ) (π : St → A → ℝ)
    (act nxt act' nxt' : ℕ → ℝ) (a0 : A) (hact : ∀ n, H ≤ n → act n = act' n)
    (hnxt : ∀ n, H ≤ n → nxt n = nxt' n)
    (h : ∀ i ≤ H, sampleTraj L P π act nxt a0 i = sampleTraj L P π act' nxt' a0 i) :
    sampleTraj L P π act nxt a0 = sampleTraj L P π act' nxt' a0 := by
  have hs : ∀ n, sampleStates L P π act nxt a0 n = sampleStates L P π act' nxt' a0 n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      by_cases hn : n + 1 ≤ H
      · have := congrArg Prod.fst (h (n + 1) hn)
        simpa [sampleTraj] using this
      · simp only [sampleStates]
        rw [ih, hact n (by omega), hnxt n (by omega)]
  funext n
  by_cases hn : n ≤ H
  · exact h n hn
  · simp only [sampleTraj]
    rw [hs n, hact n (by omega)]

lemma algStep_congr (L : LayeredSpace St H) (P : St → A → St → ℝ) (ℓ : ℕ → St → A → ℝ)
    (p : AlgParams) (a0 : A) (σ : AlgState St A) (κ : ℕ) (c c' : EpisodeCoins St A)
    (hτ : sampleTraj L P (expPolicy p.eta σ.cumG) c.act c.nxt a0 =
      sampleTraj L P (expPolicy p.eta σ.cumG) c'.act c'.nxt a0)
    (hacc : ∀ k s a, (c.acc k s a < min 1 (accProb (σ.pol k) (expPolicy p.eta σ.cumG)
        (fun i : Fin (L.layer s + 1) => sampleTraj L P (expPolicy p.eta σ.cumG) c.act c.nxt a0 i))) =
      (c'.acc k s a < min 1 (accProb (σ.pol k) (expPolicy p.eta σ.cumG)
        (fun i : Fin (L.layer s + 1) => sampleTraj L P (expPolicy p.eta σ.cumG) c.act c.nxt a0 i))))
    (hstop : ∀ k s a, (c.stop k s a < p.gamma) = (c'.stop k s a < p.gamma)) :
    algStep L P ℓ p a0 σ κ c = algStep L P ℓ p a0 σ κ c' := by
  simp only [algStep, hacc, hstop]
  rw [hτ]

variable [Nonempty A]

instance : Nonempty (Tape St A K H) := ⟨fun _ => 0⟩

lemma step_disc (L : LayeredSpace St H) (P : St → A → St → ℝ) (ℓ : ℕ → St → A → ℝ)
    (p : AlgParams) (σ : AlgState St A) (κ : ℕ) :
    Disc (tapeFilt St A K H (κ + 1))
      (fun ω => algStep L P ℓ p (Classical.arbitrary A) σ κ (coins ω κ)) := by
  set π := expPolicy p.eta σ.cumG with hπ
  set a0 := Classical.arbitrary A
  set m := tapeFilt St A K H (κ + 1)
  let τ : Tape St A K H → ℕ → St × A :=
    fun ω => sampleTraj L P π (coins ω κ).act (coins ω κ).nxt a0
  let T : Tape St A K H → Fin (H + 1) → St × A := fun ω i => τ ω i
  have hT : Disc m T := disc_pi (fun i => traj_disc L P π (fun ω => (coins ω κ).act)
    (fun ω => (coins ω κ).nxt) (fun i => act_meas κ i) (fun i => nxt_meas κ i) a0 i)
  let thr : (Fin (H + 1) → St × A) → Fin K × St × A → ℝ := fun t ksa =>
    min 1 (accProb (σ.pol ksa.1) π (fun i : Fin (L.layer ksa.2.1 + 1) =>
      t ⟨i, by have := L.layer_lt ksa.2.1; omega⟩))
  let B : Tape St A K H → Fin K × St × A → Bool × Bool := fun ω ksa =>
    (decide ((coins ω κ).acc ksa.1 ksa.2.1 ksa.2.2 < thr (T ω) ksa),
      decide ((coins ω κ).stop ksa.1 ksa.2.1 ksa.2.2 < p.gamma))
  have hB : Disc m B := by
    refine disc_bind (F := T) hT (Ψ := fun t ω ksa =>
      (decide ((coins ω κ).acc ksa.1 ksa.2.1 ksa.2.2 < thr t ksa),
        decide ((coins ω κ).stop ksa.1 ksa.2.1 ksa.2.2 < p.gamma))) (fun t => ?_)
    refine disc_pi (fun ksa => ?_)
    exact disc_bind (disc_decide_lt (acc_meas κ ksa.1 ksa.2.1 ksa.2.2) (thr t ksa))
      (Ψ := fun b ω => (b, decide ((coins ω κ).stop ksa.1 ksa.2.1 ksa.2.2 < p.gamma)))
      (fun b => disc_comp (disc_decide_lt (stop_meas κ ksa.1 ksa.2.1 ksa.2.2) p.gamma) _)
  have hZ : Disc m (fun ω => (T ω, B ω)) :=
    disc_bind hT (Ψ := fun t ω => (t, B ω)) (fun t => disc_comp hB _)
  refine disc_factor hZ (fun ω ω' hZe => ?_)
  have hTe : T ω = T ω' := congrArg Prod.fst hZe
  have hBe : B ω = B ω' := congrArg Prod.snd hZe
  have hτe : τ ω = τ ω' := by
    apply sampleTraj_tail
    · intro n hn; simp [coins, show ¬ (κ < K ∧ n < H) by omega]
    · intro n hn; simp [coins, show ¬ (κ < K ∧ n < H) by omega]
    · intro i hi; exact congrFun hTe ⟨i, by omega⟩
  apply algStep_congr L P ℓ p a0 σ κ _ _ hτe
  · intro k s a
    by_cases hk : k < K ∧ κ < K
    · have h1 := congrArg Prod.fst (congrFun hBe (⟨k, hk.1⟩, s, a))
      simp only [B] at h1
      rw [← hTe] at h1
      simp only [decide_eq_decide] at h1
      exact propext h1
    · simp [coins, dif_neg hk]
  · intro k s a
    by_cases hk : k < K ∧ κ < K
    · have h1 := congrArg Prod.snd (congrFun hBe (⟨k, hk.1⟩, s, a))
      exact propext (by simpa [B] using h1)
    · simp [coins, dif_neg hk]

lemma runState_disc (L : LayeredSpace St H) (P : St → A → St → ℝ) (ℓ : ℕ → St → A → ℝ)
    (p : AlgParams) : ∀ κ, Disc (tapeFilt St A K H κ) (fun ω => runState L P ℓ p ω κ)
  | 0 => by simp only [runState]; exact disc_const _ _
  | κ + 1 => by
    simp only [runState]
    have hmono : tapeFilt St A K H κ ≤ tapeFilt St A K H (κ + 1) := by
      unfold tapeFilt
      exact iSup₂_le fun c hc => le_iSup₂ (f := fun (c : Coord St A K H)
        (_ : coordEpisode c < κ + 1) => MeasurableSpace.comap (fun ω : Tape St A K H => ω c)
          inferInstance) c (by omega)
    exact disc_bind (disc_mono hmono (runState_disc L P ℓ p κ))
      (Ψ := fun σ ω => algStep L P ℓ p (Classical.arbitrary A) σ κ (coins ω κ))
      (fun σ => step_disc L P ℓ p σ κ)

end IntroDelayAMDP.TapeAux



open MeasureTheory

namespace IntroDelayAMDP.TapeAux

open Classical in
lemma icdf {X : Type} [Fintype X] (d : X) (q : X → ℝ) (hq : ∀ x, 0 ≤ q x)
    (hq1 : ∑ x, q x = 1) (x : X) :
    volume {u : unitInterval | sampleCat d q (u : ℝ) = x} = ENNReal.ofReal (q x) := by
  set n := Fintype.card X
  set e := Fintype.equivFin X
  let cum : ℕ → ℝ := fun j =>
    ∑ i ∈ Finset.univ.filter (fun i : Fin n => (i : ℕ) < j), q (e.symm i)
  have cum_mono : Monotone cum := by
    intro a b hab
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    · intro _ _ _; exact hq _
  have cum0 : cum 0 = 0 := by simp [cum]
  have cumn : cum n = 1 := by
    have : Finset.univ.filter (fun i : Fin n => (i : ℕ) < n) = Finset.univ := by
      ext i; simp [i.2]
    simp only [cum, this]
    rw [← hq1]; exact Equiv.sum_comp e.symm q
  have cum_succ : ∀ j : Fin n, cum (j + 1) = cum j + q (e.symm j) := by
    intro j
    have : Finset.univ.filter (fun i : Fin n => (i : ℕ) < j + 1) =
        insert j (Finset.univ.filter (fun i : Fin n => (i : ℕ) < j)) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff]; omega
    simp only [cum, this]
    rw [Finset.sum_insert (by simp), add_comm]
  have uniq : ∀ (u : ℝ) (j j' : Fin n), cum j ≤ u → u < cum (j + 1) → cum j' ≤ u →
      u < cum (j' + 1) → j = j' := by
    intro u j j' h1 h2 h3 h4
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have := cum_mono (show (j : ℕ) + 1 ≤ j' from h); linarith
    · have := cum_mono (show (j' : ℕ) + 1 ≤ j from h); linarith
  -- the sampler on `[0, 1)`
  have samp : ∀ u : ℝ, 0 ≤ u → u < 1 →
      (sampleCat d q u = x ↔ cum (e x) ≤ u ∧ u < cum (e x + 1)) := by
    intro u hu0 hu1
    have hex : ∃ j : ℕ, u < cum (j + 1) := ⟨n, by
      have := cum_mono (show n ≤ n + 1 by omega); linarith⟩
    set j₀ := Nat.find hex
    have hj₀ : u < cum (j₀ + 1) := Nat.find_spec hex
    have hj₀n : j₀ < n := by
      have hn : 0 < n := Fintype.card_pos_iff.2 ⟨x⟩
      have : j₀ ≤ n - 1 := Nat.find_min' hex (by
        rw [show n - 1 + 1 = n by omega, cumn]; exact hu1)
      omega
    have hlo : cum j₀ ≤ u := by
      rcases Nat.eq_zero_or_eq_succ_pred j₀ with h0 | h0
      · rw [h0, cum0]; exact hu0
      · have := Nat.find_min hex (show j₀ - 1 < j₀ by omega)
        rw [show j₀ - 1 + 1 = j₀ by omega] at this
        exact not_lt.1 this
    have hP : ∃ j : Fin n, (∑ i ∈ Finset.univ.filter (fun i : Fin n => (i : ℕ) < j),
        q (e.symm i)) ≤ u ∧ u < ∑ i ∈ Finset.univ.filter (fun i : Fin n => (i : ℕ) < (j : ℕ) + 1),
          q (e.symm i) := ⟨⟨j₀, hj₀n⟩, hlo, hj₀⟩
    have hsc : sampleCat d q u = e.symm (Classical.choose hP) := by
      unfold sampleCat; rw [dif_pos hP]
    have hcs := Classical.choose_spec hP
    rw [hsc]
    constructor
    · intro h
      have : Classical.choose hP = e x := by rw [← h]; simp
      rw [this] at hcs; exact hcs
    · rintro ⟨h1, h2⟩
      have := uniq u _ _ hcs.1 hcs.2 h1 h2
      rw [this]; simp
  have hb : cum (e x + 1) ≤ 1 := by rw [← cumn]; exact cum_mono (by have := (e x).2; omega)
  have ha : 0 ≤ cum (e x) := by rw [← cum0]; exact cum_mono (Nat.zero_le _)
  have hab : cum (e x) ≤ cum (e x + 1) := cum_mono (by omega)
  set B : Set unitInterval := Set.Ico ⟨cum (e x), ha, by linarith⟩ ⟨cum (e x + 1), by linarith, hb⟩
  have hsub1 : {u : unitInterval | sampleCat d q (u : ℝ) = x} ⊆ B ∪ {1} := by
    intro u hu
    by_cases h1 : (u : ℝ) = 1
    · right; exact Subtype.ext h1
    · left
      have hlt : (u : ℝ) < 1 := lt_of_le_of_ne u.2.2 h1
      exact (samp u u.2.1 hlt).1 hu
  have hsub2 : B ⊆ {u : unitInterval | sampleCat d q (u : ℝ) = x} := by
    intro u hu
    have hu' : cum (e x) ≤ (u : ℝ) ∧ (u : ℝ) < cum (e x + 1) := hu
    exact (samp u u.2.1 (by linarith [hu'.2])).2 hu'
  have hBv : volume B = ENNReal.ofReal (q x) := by
    simp only [B, unitInterval.volume_Ico]
    congr 1
    have := cum_succ (e x)
    simp only [Equiv.symm_apply_apply] at this
    linarith
  apply le_antisymm
  · calc volume {u : unitInterval | sampleCat d q (u : ℝ) = x} ≤ volume (B ∪ {1}) :=
          measure_mono hsub1
      _ ≤ volume B + volume ({1} : Set unitInterval) := measure_union_le _ _
      _ = ENNReal.ofReal (q x) := by rw [hBv, measure_singleton, add_zero]
  · rw [← hBv]; exact measure_mono hsub2

variable {St A : Type} [Fintype St] [DecidableEq St] [Fintype A] {H K : ℕ}

lemma traj_prefix_iff (L : LayeredSpace St H) (P : St → A → St → ℝ) (π : St → A → ℝ)
    (act nxt : ℕ → ℝ) (a0 : A) (t : ℕ → St × A) : ∀ n,
    (∀ i ≤ n, sampleTraj L P π act nxt a0 i = t i) ↔
      ((t 0).1 = L.s0 ∧ (∀ i ≤ n, sampleCat a0 (π (t i).1) (act i) = (t i).2) ∧
        (∀ i < n, sampleCat (t i).1 (P (t i).1 (t i).2) (nxt i) = (t (i + 1)).1)) := by
  intro n
  induction n with
  | zero =>
    constructor
    · intro h
      have h0 := h 0 le_rfl
      simp only [sampleTraj, sampleStates] at h0
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h0
      refine ⟨h1.symm, fun i hi => ?_, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
      obtain rfl : i = 0 := by omega
      rw [← h1]; exact h2
    · rintro ⟨h1, h2, -⟩ i hi
      obtain rfl : i = 0 := by omega
      have := h2 0 le_rfl
      rw [h1] at this
      simp only [sampleTraj, sampleStates]
      exact Prod.ext h1.symm this
  | succ n ih =>
    have split : (∀ i ≤ n + 1, sampleTraj L P π act nxt a0 i = t i) ↔
        (∀ i ≤ n, sampleTraj L P π act nxt a0 i = t i) ∧
          sampleTraj L P π act nxt a0 (n + 1) = t (n + 1) := by
      constructor
      · intro h; exact ⟨fun i hi => h i (by omega), h _ le_rfl⟩
      · rintro ⟨h1, h2⟩ i hi
        rcases Nat.lt_or_ge i (n + 1) with h | h
        · exact h1 i (by omega)
        · obtain rfl : i = n + 1 := by omega
          exact h2
    rw [split, ih]
    constructor
    · rintro ⟨⟨h1, h2, h3⟩, h4⟩
      have hn : sampleTraj L P π act nxt a0 n = t n := ((ih.2 ⟨h1, h2, h3⟩) n le_rfl)
      simp only [sampleTraj] at hn h4
      obtain ⟨hn1, hn2⟩ := Prod.ext_iff.1 hn
      obtain ⟨h41, h42⟩ := Prod.ext_iff.1 h4
      dsimp only at hn1 hn2 h41 h42
      simp only [sampleStates] at h41 h42
      rw [hn2, hn1] at h41
      refine ⟨h1, fun i hi => ?_, fun i hi => ?_⟩
      · rcases Nat.lt_or_ge i (n + 1) with h | h
        · exact h2 i (by omega)
        · obtain rfl : i = n + 1 := by omega
          rw [hn2, hn1, h41] at h42; exact h42
      · rcases Nat.lt_or_ge i n with h | h
        · exact h3 i h
        · obtain rfl : i = n := by omega
          exact h41
    · rintro ⟨h1, h2, h3⟩
      have hprev : ∀ i ≤ n, sampleTraj L P π act nxt a0 i = t i :=
        ih.2 ⟨h1, fun i hi => h2 i (by omega), fun i hi => h3 i (by omega)⟩
      refine ⟨⟨h1, fun i hi => h2 i (by omega), fun i hi => h3 i (by omega)⟩, ?_⟩
      have hn := hprev n le_rfl
      simp only [sampleTraj] at hn ⊢
      obtain ⟨hn1, hn2⟩ := Prod.ext_iff.1 hn
      dsimp only at hn1 hn2
      have hs : sampleStates L P π act nxt a0 (n + 1) = (t (n + 1)).1 := by
        simp only [sampleStates]; rw [hn2, hn1]; exact h3 n (by omega)
      rw [hs]
      exact Prod.ext rfl (h2 (n + 1) le_rfl)


set_option linter.unusedSectionVars false

/-- the σ-algebra of the sets determined by the past coordinates -/
def pastAlg (κ : ℕ) : MeasurableSpace (Tape St A K H) where
  MeasurableSet' S := ∀ ω ω' : Tape St A K H, (∀ c, coordEpisode c < κ → ω c = ω' c) →
    (ω ∈ S ↔ ω' ∈ S)
  measurableSet_empty := by intro ω ω' _; simp
  measurableSet_compl S hS ω ω' h := by
    simp only [Set.mem_compl_iff]; exact not_congr (hS ω ω' h)
  measurableSet_iUnion f hf ω ω' h := by
    simp only [Set.mem_iUnion]; exact exists_congr (fun i => hf i ω ω' h)

lemma tapeFilt_le_pastAlg (κ : ℕ) : tapeFilt St A K H κ ≤ pastAlg κ := by
  unfold tapeFilt
  refine iSup₂_le fun c hc => ?_
  intro S hS
  obtain ⟨T, -, rfl⟩ := hS
  show ∀ ω ω' : Tape St A K H, (∀ c, coordEpisode c < κ → ω c = ω' c) →
    (ω ∈ (fun ω : Tape St A K H => ω c) ⁻¹' T ↔ ω' ∈ (fun ω : Tape St A K H => ω c) ⁻¹' T)
  intro ω ω' h
  simp only [Set.mem_preimage, h c hc]

lemma past_set {κ : ℕ} {S : Set (Tape St A K H)} (hS : MeasurableSet[tapeFilt St A K H κ] S)
    {ω ω' : Tape St A K H} (h : ∀ c, coordEpisode c < κ → ω c = ω' c) : (ω ∈ S ↔ ω' ∈ S) := by
  have := tapeFilt_le_pastAlg κ S hS
  exact this ω ω' h

lemma past_fun {κ : ℕ} {φ : Tape St A K H → ℝ} (hφ : Measurable[tapeFilt St A K H κ] φ)
    {ω ω' : Tape St A K H} (h : ∀ c, coordEpisode c < κ → ω c = ω' c) : φ ω = φ ω' :=
  ((past_set (hφ (measurableSet_singleton (φ ω))) h).1 rfl).symm

lemma past_disc {κ : ℕ} {X : Type*} {F : Tape St A K H → X}
    (hF : Disc (tapeFilt St A K H κ) F)
    {ω ω' : Tape St A K H} (h : ∀ c, coordEpisode c < κ → ω c = ω' c) : F ω = F ω' :=
  ((past_set (hF.2 (F ω)) h).1 rfl).symm

lemma tapeFilt_le (κ : ℕ) :
    tapeFilt St A K H κ ≤ (inferInstance : MeasurableSpace (Tape St A K H)) := by
  unfold tapeFilt
  exact iSup₂_le fun c _ => (measurable_pi_apply c).comap_le

lemma tapeFilt_mono {κ κ' : ℕ} (h : κ ≤ κ') : tapeFilt St A K H κ ≤ tapeFilt St A K H κ' := by
  unfold tapeFilt
  exact iSup₂_le fun c hc => le_iSup₂ (f := fun (c : Coord St A K H)
    (_ : coordEpisode c < κ') => MeasurableSpace.comap (fun ω : Tape St A K H => ω c)
      inferInstance) c (by omega)

variable [Nonempty A]

lemma alg1Traj_disc (L : LayeredSpace St H) (P : St → A → St → ℝ) (ℓ : ℕ → St → A → ℝ)
    (p : AlgParams) (κ i : ℕ) :
    Disc (tapeFilt St A K H (κ + 1)) (fun ω => alg1Traj L P ℓ p ω κ i) := by
  simp only [alg1Traj, alg1Policy]
  exact disc_bind (disc_mono (tapeFilt_mono (by omega)) (runState_disc L P ℓ p κ))
    (Ψ := fun σ ω => sampleTraj L P (expPolicy p.eta σ.cumG) (coins ω κ).act (coins ω κ).nxt
      (Classical.arbitrary A) i)
    (fun σ => traj_disc L P _ (fun ω => (coins ω κ).act) (fun ω => (coins ω κ).nxt)
      (fun i => act_meas κ i) (fun i => nxt_meas κ i) _ i)

lemma expPolicy_nonneg (η : ℝ) (G : St → A → ℝ) (s : St) (a : A) : 0 ≤ expPolicy η G s a := by
  unfold expPolicy
  exact div_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)

lemma expPolicy_sum (η : ℝ) (G : St → A → ℝ) (s : St) : ∑ a, expPolicy η G s a = 1 := by
  unfold expPolicy
  rw [← Finset.sum_div]
  exact div_self (Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty).ne'

lemma trajProb_abs_le (L : LayeredSpace St H) (P : St → A → St → ℝ) (hP : IsTransition L P)
    (η : ℝ) (G : St → A → ℝ) {h : ℕ} (t : Fin (h + 1) → St × A) :
    |trajProb L P (expPolicy η G) t| ≤ 1 := by
  have hP1 : ∀ s a s', P s a s' ≤ 1 := by
    intro s a s'
    by_cases hl : L.layer s + 1 < H
    · rw [← hP.2.2 s a hl]
      exact Finset.single_le_sum (fun j _ => hP.1 s a j) (Finset.mem_univ s')
    · by_contra hc
      have := hP.2.1 s a s' (by intro h0; rw [h0] at hc; norm_num at hc)
      have := L.layer_lt s'
      omega
  have hπ1 : ∀ s a, expPolicy η G s a ≤ 1 := by
    intro s a
    rw [← expPolicy_sum η G s]
    exact Finset.single_le_sum (fun j _ => expPolicy_nonneg η G s j) (Finset.mem_univ a)
  unfold trajProb
  have h1 : 0 ≤ ∏ i : Fin h, P (t i.castSucc).1 (t i.castSucc).2 (t i.succ).1 :=
    Finset.prod_nonneg fun i _ => hP.1 _ _ _
  have h2 : ∏ i : Fin h, P (t i.castSucc).1 (t i.castSucc).2 (t i.succ).1 ≤ 1 :=
    Finset.prod_le_one (fun i _ => hP.1 _ _ _) (fun i _ => hP1 _ _ _)
  have h3 : 0 ≤ ∏ i, expPolicy η G (t i).1 (t i).2 :=
    Finset.prod_nonneg fun i _ => expPolicy_nonneg η G _ _
  have h4 : ∏ i, expPolicy η G (t i).1 (t i).2 ≤ 1 :=
    Finset.prod_le_one (fun i _ => expPolicy_nonneg η G _ _) (fun i _ => hπ1 _ _)
  have h0 : (0 : ℝ) ≤ (if (t 0).1 = L.s0 then 1 else 0) := by split_ifs <;> norm_num
  have h0' : (if (t 0).1 = L.s0 then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
  rw [abs_of_nonneg (mul_nonneg (mul_nonneg h0 h1) h3)]
  calc _ ≤ (1 : ℝ) * 1 * 1 := by gcongr
    _ = 1 := by norm_num

end IntroDelayAMDP.TapeAux


open MeasureTheory

namespace IntroDelayAMDP.TapeAux
set_option linter.unusedSectionVars false

lemma pi_box {ι : Type*} [Fintype ι] [DecidableEq ι] {m n : ℕ} (a : Fin m → ι) (b : Fin n → ι)
    (ha : Function.Injective a) (hb : Function.Injective b) (hab : ∀ i j, a i ≠ b j)
    (U : Fin m → Set unitInterval) (V : Fin n → Set unitInterval) :
    (Measure.pi fun _ : ι => (volume : Measure unitInterval))
        {y | (∀ i, y (a i) ∈ U i) ∧ ∀ j, y (b j) ∈ V j} =
      (∏ i, volume (U i)) * ∏ j, volume (V j) := by
  set W : ι → Set unitInterval := fun c =>
    {u | ∀ i, a i = c → u ∈ U i} ∩ {u | ∀ j, b j = c → u ∈ V j} with hW
  have hset : {y : ι → unitInterval | (∀ i, y (a i) ∈ U i) ∧ ∀ j, y (b j) ∈ V j} =
      Set.pi Set.univ W := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_implies, hW, Set.mem_inter_iff]
    constructor
    · rintro ⟨h1, h2⟩ c
      exact ⟨fun i hi => hi ▸ h1 i, fun j hj => hj ▸ h2 j⟩
    · intro h
      exact ⟨fun i => (h (a i)).1 i rfl, fun j => (h (b j)).2 j rfl⟩
  rw [hset, Measure.pi_pi]
  have hWa : ∀ i, W (a i) = U i := by
    intro i; ext u
    simp only [hW, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h1, -⟩; exact h1 i rfl
    · intro hu
      exact ⟨fun i' h => (ha h) ▸ hu, fun j h => absurd h.symm (hab i j)⟩
  have hWb : ∀ j, W (b j) = V j := by
    intro j; ext u
    simp only [hW, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨-, h2⟩; exact h2 j rfl
    · intro hu
      exact ⟨fun i h => absurd h (hab i j), fun j' h => (hb h) ▸ hu⟩
  have hWo : ∀ c ∉ Finset.univ.image a ∪ Finset.univ.image b, W c = Set.univ := by
    intro c hc
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, not_or,
      not_exists] at hc
    ext u
    simp only [hW, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact ⟨fun i h => absurd h (hc.1 i), fun j h => absurd h (hc.2 j)⟩
  rw [← Finset.prod_subset (Finset.subset_univ (Finset.univ.image a ∪ Finset.univ.image b))
    (fun c _ hc => by rw [hWo c hc, measure_univ])]
  have hdisj : Disjoint (Finset.univ.image a) (Finset.univ.image b) := by
    rw [Finset.disjoint_left]
    intro c hca hcb
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hca hcb
    obtain ⟨i, rfl⟩ := hca
    obtain ⟨j, hj⟩ := hcb
    exact hab i j hj.symm
  rw [Finset.prod_union hdisj, Finset.prod_image (fun x _ y _ h => ha h),
    Finset.prod_image (fun x _ y _ h => hb h)]
  simp only [hWa, hWb]

variable {St A : Type} [Fintype St] [DecidableEq St] [Fintype A] {H K : ℕ}

lemma layer_dichotomy (L : LayeredSpace St H) (P : St → A → St → ℝ) (hP : IsTransition L P)
    {h : ℕ} (t : Fin (h + 1) → St × A) (h0 : (t 0).1 = L.s0) :
    (∀ j : Fin h, L.layer (t j.castSucc).1 = j) ∨
      (∃ j : Fin h, L.layer (t j.castSucc).1 = j ∧
        P (t j.castSucc).1 (t j.castSucc).2 (t j.succ).1 = 0) := by
  by_contra hc
  rw [not_or] at hc
  obtain ⟨hc1, hc2⟩ := hc
  simp only [not_exists, not_and] at hc2
  apply hc1
  have key : ∀ n (hn : n < h), L.layer (t (⟨n, hn⟩ : Fin h).castSucc).1 = n := by
    intro n
    induction n with
    | zero =>
      intro hn
      have : (⟨0, hn⟩ : Fin h).castSucc = 0 := rfl
      rw [this, h0, L.layer_s0]
    | succ n ih =>
      intro hn
      have h1 := ih (by omega)
      have h2 := hc2 ⟨n, by omega⟩ h1
      have h3 := hP.2.1 _ _ _ h2
      have : (⟨n + 1, hn⟩ : Fin h).castSucc = (⟨n, by omega⟩ : Fin h).succ := by
        ext; simp
      rw [this, h3, h1]
  intro j
  exact key j.1 j.2


lemma box_trajProb (L : LayeredSpace St H) (P : St → A → St → ℝ) (hP : IsTransition L P)
    (π : St → A → ℝ) (hπ0 : ∀ s a, 0 ≤ π s a) (hπ1 : ∀ s, ∑ a, π s a = 1) (a0 : A) {h : ℕ}
    (hh : h < H) (t : Fin (h + 1) → St × A) (h0 : (t 0).1 = L.s0) :
    ((∏ i : Fin (h + 1), volume {u : unitInterval | sampleCat a0 (π (t i).1) (u : ℝ) = (t i).2}) *
      ∏ j : Fin h, volume {u : unitInterval | sampleCat (t j.castSucc).1
        (P (t j.castSucc).1 (t j.castSucc).2) (u : ℝ) = (t j.succ).1}).toReal =
      trajProb L P π t := by
  have hact : ∀ i : Fin (h + 1),
      volume {u : unitInterval | sampleCat a0 (π (t i).1) (u : ℝ) = (t i).2} =
        ENNReal.ofReal (π (t i).1 (t i).2) :=
    fun i => icdf a0 _ (hπ0 _) (hπ1 _) _
  simp only [hact]
  unfold trajProb
  rw [if_pos h0, one_mul]
  rcases layer_dichotomy L P hP t h0 with hl | ⟨j, hj, hz⟩
  · have hnxt : ∀ j : Fin h, volume {u : unitInterval | sampleCat (t j.castSucc).1
        (P (t j.castSucc).1 (t j.castSucc).2) (u : ℝ) = (t j.succ).1} =
          ENNReal.ofReal (P (t j.castSucc).1 (t j.castSucc).2 (t j.succ).1) := by
      intro j
      exact icdf _ _ (hP.1 _ _) (hP.2.2 _ _ (by rw [hl j]; omega)) _
    simp only [hnxt]
    rw [ENNReal.toReal_mul, ENNReal.toReal_prod, ENNReal.toReal_prod]
    simp only [ENNReal.toReal_ofReal (hπ0 _ _), ENNReal.toReal_ofReal (hP.1 _ _ _)]
    ring
  · have hv : volume {u : unitInterval | sampleCat (t j.castSucc).1
        (P (t j.castSucc).1 (t j.castSucc).2) (u : ℝ) = (t j.succ).1} = 0 := by
      rw [icdf _ _ (hP.1 _ _) (hP.2.2 _ _ (by rw [hj]; omega)) _, hz, ENNReal.ofReal_zero]
    rw [Finset.prod_eq_zero (Finset.mem_univ j) hv, Finset.prod_eq_zero (Finset.mem_univ j) hz]
    simp


lemma traj_eq_iff (L : LayeredSpace St H) (P : St → A → St → ℝ) (π : St → A → ℝ)
    (act nxt : ℕ → ℝ) (a0 : A) {h : ℕ} (t : Fin (h + 1) → St × A) :
    ((fun i : Fin (h + 1) => sampleTraj L P π act nxt a0 i) = t) ↔
      ((t 0).1 = L.s0 ∧ (∀ i : Fin (h + 1), sampleCat a0 (π (t i).1) (act i) = (t i).2) ∧
        ∀ j : Fin h, sampleCat (t j.castSucc).1 (P (t j.castSucc).1 (t j.castSucc).2) (nxt j) =
          (t j.succ).1) := by
  set tt : ℕ → St × A := fun n => t ⟨min n h, by omega⟩ with htt_def
  have htt : ∀ i : Fin (h + 1), tt i = t i := by
    intro i; simp only [htt_def]; congr 1; ext; simp; omega
  have htt' : ∀ n (hn : n ≤ h), tt n = t ⟨n, by omega⟩ := by
    intro n hn; simp only [htt_def]; congr 1; ext; simp; omega
  have key := traj_prefix_iff L P π act nxt a0 tt h
  rw [funext_iff]
  have e1 : (∀ i : Fin (h + 1), sampleTraj L P π act nxt a0 i = t i) ↔
      (∀ i ≤ h, sampleTraj L P π act nxt a0 i = tt i) := by
    constructor
    · intro H1 i hi; rw [htt' i hi]; exact H1 ⟨i, by omega⟩
    · intro H1 i; rw [← htt i]; exact H1 i (by omega)
  rw [e1, key]
  have e0 : tt 0 = t 0 := htt 0
  rw [e0]
  apply and_congr Iff.rfl
  apply and_congr
  · constructor
    · intro H1 i; rw [← htt i]; exact H1 i (by omega)
    · intro H1 i hi; rw [htt' i hi]; exact H1 ⟨i, by omega⟩
  · constructor
    · intro H1 j
      have := H1 j (by omega)
      rw [htt' j (by omega), htt' (j + 1) (by omega)] at this
      exact this
    · intro H1 i hi
      rw [htt' i (by omega), htt' (i + 1) (by omega)]
      exact H1 ⟨i, hi⟩


instance tape_prob : IsProbabilityMeasure (tapeMeasure St A K H) := by
  unfold tapeMeasure; infer_instance

lemma integrable_bdd {g : Tape St A K H → ℝ} (hg : Measurable g) {B : ℝ} (hB : ∀ ω, |g ω| ≤ B) :
    Integrable g (tapeMeasure St A K H) :=
  Integrable.of_bound hg.aestronglyMeasurable B
    (Filter.Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hB ω)

/-- split of the tape into the past coordinates and the rest -/
abbrev pastP (κ : ℕ) : Coord St A K H → Prop := fun c => coordEpisode c < κ

lemma esymm_apply (κ : ℕ) (x : (c : Subtype (pastP (St := St) (A := A) (K := K) (H := H) κ)) → unitInterval)
    (y : (c : {c : Coord St A K H // ¬ pastP κ c}) → unitInterval) (c : Coord St A K H) :
    (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Coord St A K H => unitInterval) (pastP κ)).symm
      (x, y) c = if h : pastP κ c then x ⟨c, h⟩ else y ⟨c, h⟩ := rfl

lemma split_integral (κ : ℕ) {g : Tape St A K H → ℝ} (hg : Integrable g (tapeMeasure St A K H)) :
    ∫ ω, g ω ∂(tapeMeasure St A K H) =
      ∫ x, ∫ y, g ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Coord St A K H => unitInterval)
        (pastP κ)).symm (x, y)) ∂(Measure.pi fun _ => volume) ∂(Measure.pi fun _ => volume) := by
  set e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Coord St A K H => unitInterval)
    (pastP κ)
  have hmp : MeasurePreserving e (tapeMeasure St A K H) _ :=
    measurePreserving_piEquivPiSubtypeProd (fun _ => volume) (pastP κ)
  rw [← hmp.symm.integral_comp' g]
  have hint := (hmp.symm.integrable_comp_emb e.symm.measurableEmbedding).2 hg
  exact integral_prod _ hint


variable [Nonempty A]

lemma traj_fiber_meas (L : LayeredSpace St H) (P : St → A → St → ℝ) (ℓ : ℕ → St → A → ℝ)
    (p : AlgParams) (κ h : ℕ) (t : Fin (h + 1) → St × A) :
    MeasurableSet {ω : Tape St A K H | (fun i : Fin (h + 1) => alg1Traj L P ℓ p ω κ i) = t} :=
  tapeFilt_le (κ + 1) _ ((disc_pi (F := fun ω (i : Fin (h + 1)) => alg1Traj L P ℓ p ω κ i)
    (fun i => alg1Traj_disc L P ℓ p κ i)).2 t)

/-- inner integral: the law of the trajectory prefix with the past frozen -/
lemma inner_law (L : LayeredSpace St H) (P : St → A → St → ℝ) (hP : IsTransition L P)
    (ℓ : ℕ → St → A → ℝ) (p : AlgParams) (κ : ℕ) (hκ : κ < K) (h : ℕ) (hh : h < H)
    (t : Fin (h + 1) → St × A) (x : (c : Subtype (pastP (St := St) (A := A) (K := K) (H := H) κ)) → unitInterval) :
    ((Measure.pi fun _ : {c : Coord St A K H // ¬ pastP κ c} => (volume : Measure unitInterval))
      {y | (fun i : Fin (h + 1) => alg1Traj L P ℓ p
        ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Coord St A K H => unitInterval)
          (pastP κ)).symm (x, y)) κ i) = t}).toReal =
      trajProb L P (alg1Policy L P ℓ p ((MeasurableEquiv.piEquivPiSubtypeProd
        (fun _ : Coord St A K H => unitInterval) (pastP κ)).symm (x, fun _ => 0)) κ) t := by
  classical
  set e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Coord St A K H => unitInterval)
    (pastP κ) with he
  set y₀ : {c : Coord St A K H // ¬ pastP κ c} → unitInterval := fun _ => 0
  set π0 := alg1Policy L P ℓ p (e.symm (x, y₀)) κ with hπ0
  have hagree : ∀ y : {c : Coord St A K H // ¬ pastP κ c} → unitInterval, ∀ c, coordEpisode c < κ →
      e.symm (x, y) c = e.symm (x, y₀) c := by
    intro y c hc
    rw [he, esymm_apply, esymm_apply, dif_pos hc, dif_pos hc]
  have hπ : ∀ y : {c : Coord St A K H // ¬ pastP κ c} → unitInterval, alg1Policy L P ℓ p (e.symm (x, y)) κ = π0 := by
    intro y
    simp only [hπ0, alg1Policy]
    rw [past_disc (runState_disc L P ℓ p κ) (hagree y)]
  let actC : Fin (h + 1) → {c : Coord St A K H // ¬ pastP κ c} := fun i =>
    ⟨Sum.inl (⟨κ, hκ⟩, ⟨i, by omega⟩), by simp [pastP, coordEpisode]⟩
  let nxtC : Fin h → {c : Coord St A K H // ¬ pastP κ c} := fun j =>
    ⟨Sum.inr (Sum.inl (⟨κ, hκ⟩, ⟨j, by omega⟩)), by simp [pastP, coordEpisode]⟩
  have hact : ∀ (y : {c : Coord St A K H // ¬ pastP κ c} → unitInterval) (i : Fin (h + 1)),
      (coins (e.symm (x, y)) κ).act i = (y (actC i) : ℝ) := by
    intro y i
    simp only [coins]
    rw [dif_pos ⟨hκ, by omega⟩, he, esymm_apply, dif_neg (by simp [pastP, coordEpisode])]
  have hnxt : ∀ (y : {c : Coord St A K H // ¬ pastP κ c} → unitInterval) (j : Fin h),
      (coins (e.symm (x, y)) κ).nxt j = (y (nxtC j) : ℝ) := by
    intro y j
    simp only [coins]
    rw [dif_pos ⟨hκ, by omega⟩, he, esymm_apply, dif_neg (by simp [pastP, coordEpisode])]
  have hset : {y : {c : Coord St A K H // ¬ pastP κ c} → unitInterval | (fun i : Fin (h + 1) => alg1Traj L P ℓ p
        (e.symm (x, y)) κ i) = t} =
      {y | (t 0).1 = L.s0 ∧ (∀ i : Fin (h + 1), sampleCat (Classical.arbitrary A) (π0 (t i).1)
          (y (actC i) : ℝ) = (t i).2) ∧
        ∀ j : Fin h, sampleCat (t j.castSucc).1 (P (t j.castSucc).1 (t j.castSucc).2)
          (y (nxtC j) : ℝ) = (t j.succ).1} := by
    ext y
    simp only [Set.mem_ofPred_eq, alg1Traj]
    rw [traj_eq_iff, hπ y]
    simp only [hact, hnxt]
  rw [hset]
  by_cases h0 : (t 0).1 = L.s0
  · have hset2 : {y : {c : Coord St A K H // ¬ pastP κ c} → unitInterval | (t 0).1 = L.s0 ∧
        (∀ i : Fin (h + 1), sampleCat (Classical.arbitrary A) (π0 (t i).1)
          (y (actC i) : ℝ) = (t i).2) ∧
        ∀ j : Fin h, sampleCat (t j.castSucc).1 (P (t j.castSucc).1 (t j.castSucc).2)
          (y (nxtC j) : ℝ) = (t j.succ).1} =
        {y | (∀ i, y (actC i) ∈ {u : unitInterval | sampleCat (Classical.arbitrary A)
            (π0 (t i).1) (u : ℝ) = (t i).2}) ∧
          ∀ j, y (nxtC j) ∈ {u : unitInterval | sampleCat (t j.castSucc).1
            (P (t j.castSucc).1 (t j.castSucc).2) (u : ℝ) = (t j.succ).1}} := by
      ext y
      simp only [Set.mem_ofPred_eq, h0, true_and]
    rw [hset2, pi_box actC nxtC]
    · exact box_trajProb L P hP π0 (fun s a => expPolicy_nonneg _ _ s a)
        (fun s => expPolicy_sum _ _ s) _ hh t h0
    · intro i j hij
      simp only [actC, Subtype.mk.injEq, Sum.inl.injEq, Prod.mk.injEq, Fin.mk.injEq, true_and] at hij
      exact Fin.ext hij
    · intro i j hij
      simp only [nxtC, Subtype.mk.injEq, Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq,
        Fin.mk.injEq, true_and] at hij
      exact Fin.ext hij
    · intro i j hij
      simp [actC, nxtC] at hij
  · have : {y : {c : Coord St A K H // ¬ pastP κ c} → unitInterval | (t 0).1 = L.s0 ∧
        (∀ i : Fin (h + 1), sampleCat (Classical.arbitrary A) (π0 (t i).1)
          (y (actC i) : ℝ) = (t i).2) ∧
        ∀ j : Fin h, sampleCat (t j.castSucc).1 (P (t j.castSucc).1 (t j.castSucc).2)
          (y (nxtC j) : ℝ) = (t j.succ).1} = ∅ := by
      ext y; simp [h0]
    rw [this, measure_empty, ENNReal.toReal_zero]
    unfold trajProb
    rw [if_neg h0]; ring


open Classical in
lemma KL (L : LayeredSpace St H) (P : St → A → St → ℝ) (hP : IsTransition L P)
    (ℓ : ℕ → St → A → ℝ) (p : AlgParams) (κ : ℕ) (hκ : κ < K) (h : ℕ) (hh : h < H)
    (t : Fin (h + 1) → St × A) (φ : Tape St A K H → ℝ) (hφ : Measurable[tapeFilt St A K H κ] φ)
    {B : ℝ} (hB : ∀ ω, |φ ω| ≤ B) :
    ∫ ω, φ ω * (if (fun i : Fin (h + 1) => alg1Traj L P ℓ p ω κ i) = t then 1 else 0)
        ∂(tapeMeasure St A K H) =
      ∫ ω, φ ω * trajProb L P (alg1Policy L P ℓ p ω κ) t ∂(tapeMeasure St A K H) := by
  have hφm : Measurable φ := hφ.mono (tapeFilt_le κ) le_rfl
  have hE := traj_fiber_meas (K := K) L P ℓ p κ h t
  have hind : Measurable (fun ω : Tape St A K H =>
      if (fun i : Fin (h + 1) => alg1Traj L P ℓ p ω κ i) = t then (1 : ℝ) else 0) :=
    Measurable.ite hE measurable_const measurable_const
  have htp : Measurable[tapeFilt St A K H κ]
      (fun ω => trajProb L P (alg1Policy L P ℓ p ω κ) t) := by
    simp only [alg1Policy]
    exact disc_measurable (runState_disc L P ℓ p κ)
      (fun σ => trajProb L P (expPolicy p.eta σ.cumG) t)
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB (fun _ => 0))
  have int1 : Integrable (fun ω => φ ω * (if (fun i : Fin (h + 1) => alg1Traj L P ℓ p ω κ i) = t
      then (1 : ℝ) else 0)) (tapeMeasure St A K H) := by
    refine integrable_bdd (hφm.mul hind) (B := B) (fun ω => ?_)
    rw [abs_mul]
    have : |(if (fun i : Fin (h + 1) => alg1Traj L P ℓ p ω κ i) = t then (1 : ℝ) else 0)| ≤ 1 := by
      split_ifs <;> simp
    calc _ ≤ B * 1 := mul_le_mul (hB ω) this (abs_nonneg _) hB0
      _ = B := mul_one B
  have int2 : Integrable (fun ω => φ ω * trajProb L P (alg1Policy L P ℓ p ω κ) t)
      (tapeMeasure St A K H) := by
    refine integrable_bdd (hφm.mul (htp.mono (tapeFilt_le κ) le_rfl)) (B := B) (fun ω => ?_)
    rw [abs_mul]
    calc _ ≤ B * 1 := mul_le_mul (hB ω) (trajProb_abs_le L P hP _ _ t) (abs_nonneg _) hB0
      _ = B := mul_one B
  rw [split_integral κ int1, split_integral κ int2]
  congr 1
  ext x
  set e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Coord St A K H => unitInterval)
    (pastP κ) with he
  set y₀ : {c : Coord St A K H // ¬ pastP κ c} → unitInterval := fun _ => 0
  have hagree : ∀ y : {c : Coord St A K H // ¬ pastP κ c} → unitInterval, ∀ c,
      coordEpisode c < κ → e.symm (x, y) c = e.symm (x, y₀) c := by
    intro y c hc
    rw [he, esymm_apply, esymm_apply, dif_pos hc, dif_pos hc]
  have hφx : ∀ y, φ (e.symm (x, y)) = φ (e.symm (x, y₀)) := fun y => past_fun hφ (hagree y)
  have htx : ∀ y, trajProb L P (alg1Policy L P ℓ p (e.symm (x, y)) κ) t =
      trajProb L P (alg1Policy L P ℓ p (e.symm (x, y₀)) κ) t :=
    fun y => past_fun htp (hagree y)
  set E := {y : {c : Coord St A K H // ¬ pastP κ c} → unitInterval |
    (fun i : Fin (h + 1) => alg1Traj L P ℓ p (e.symm (x, y)) κ i) = t} with hEdef
  have hEm : MeasurableSet E :=
    hE.preimage (e.symm.measurable.comp measurable_prodMk_left)
  have h1 : (fun y => φ (e.symm (x, y)) *
      (if (fun i : Fin (h + 1) => alg1Traj L P ℓ p (e.symm (x, y)) κ i) = t then (1 : ℝ) else 0)) =
      fun y => φ (e.symm (x, y₀)) * E.indicator 1 y := by
    funext y
    rw [hφx y]
    congr 1
    by_cases hy : y ∈ E
    · have hy' : (fun i : Fin (h + 1) => alg1Traj L P ℓ p (e.symm (x, y)) κ i) = t := hy
      rw [Set.indicator_of_mem hy, if_pos hy']; rfl
    · have hy' : ¬ (fun i : Fin (h + 1) => alg1Traj L P ℓ p (e.symm (x, y)) κ i) = t := hy
      rw [Set.indicator_of_notMem hy, if_neg hy']
  have h2 : (fun y => φ (e.symm (x, y)) * trajProb L P (alg1Policy L P ℓ p (e.symm (x, y)) κ) t) =
      fun _ => φ (e.symm (x, y₀)) * trajProb L P (alg1Policy L P ℓ p (e.symm (x, y₀)) κ) t := by
    funext y; rw [hφx y, htx y]
  rw [h1, h2, integral_const_mul, integral_indicator_one hEm, measureReal_def, hEdef,
    inner_law L P hP ℓ p κ hκ h hh t x, integral_const, probReal_univ, one_smul]


open Classical in
theorem traj_condExp_main (L : LayeredSpace St H) (P : St → A → St → ℝ) (hP : IsTransition L P)
    (ℓ : ℕ → St → A → ℝ) (p : AlgParams) (κ : ℕ) (hκ : κ < K) (h : ℕ) (hh : h < H)
    (f : Tape St A K H → (Fin (h + 1) → St × A) → ℝ)
    (hf : ∀ t, Measurable[tapeFilt St A K H κ] (fun ω => f ω t))
    (hfb : ∃ B : ℝ, ∀ ω t, |f ω t| ≤ B) :
    (tapeMeasure St A K H)[fun ω => f ω (fun i => alg1Traj L P ℓ p ω κ i) | tapeFilt St A K H κ]
      =ᵐ[tapeMeasure St A K H]
        fun ω => ∑ t, trajProb L P (alg1Policy L P ℓ p ω κ) t * f ω t := by
  obtain ⟨B, hB⟩ := hfb
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB (fun _ => 0) (fun _ => (L.s0, Classical.arbitrary A)))
  have hfm : ∀ t, Measurable (fun ω => f ω t) := fun t => (hf t).mono (tapeFilt_le κ) le_rfl
  have hpt : ∀ ω, f ω (fun i : Fin (h + 1) => alg1Traj L P ℓ p ω κ i) =
      ∑ t, f ω t * (if (fun i : Fin (h + 1) => alg1Traj L P ℓ p ω κ i) = t then 1 else 0) := by
    intro ω
    simp only [mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq]; simp
  have hind : ∀ t, Measurable (fun ω : Tape St A K H =>
      if (fun i : Fin (h + 1) => alg1Traj L P ℓ p ω κ i) = t then (1 : ℝ) else 0) :=
    fun t => Measurable.ite (traj_fiber_meas L P ℓ p κ h t) measurable_const measurable_const
  have htp : ∀ t : Fin (h + 1) → St × A, Measurable[tapeFilt St A K H κ]
      (fun ω => trajProb L P (alg1Policy L P ℓ p ω κ) t) := by
    intro t
    simp only [alg1Policy]
    exact disc_measurable (runState_disc L P ℓ p κ)
      (fun σ => trajProb L P (expPolicy p.eta σ.cumG) t)
  have hFm : Measurable (fun ω => f ω (fun i : Fin (h + 1) => alg1Traj L P ℓ p ω κ i)) := by
    have : (fun ω => f ω (fun i : Fin (h + 1) => alg1Traj L P ℓ p ω κ i)) = fun ω =>
        ∑ t, f ω t * (if (fun i : Fin (h + 1) => alg1Traj L P ℓ p ω κ i) = t then 1 else 0) :=
      funext hpt
    rw [this]
    exact Finset.measurable_sum _ (fun t _ => (hfm t).mul (hind t))
  have hFint : Integrable (fun ω => f ω (fun i : Fin (h + 1) => alg1Traj L P ℓ p ω κ i))
      (tapeMeasure St A K H) := integrable_bdd hFm (fun ω => hB ω _)
  have hGm : Measurable[tapeFilt St A K H κ]
      (fun ω => ∑ t, trajProb L P (alg1Policy L P ℓ p ω κ) t * f ω t) :=
    Finset.measurable_sum _ (fun t _ => (htp t).mul (hf t))
  have hGb : ∀ ω, |∑ t, trajProb L P (alg1Policy L P ℓ p ω κ) t * f ω t| ≤
      (Fintype.card (Fin (h + 1) → St × A) : ℝ) * B := by
    intro ω
    calc _ ≤ ∑ t, |trajProb L P (alg1Policy L P ℓ p ω κ) t * f ω t| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _t : Fin (h + 1) → St × A, B := by
          apply Finset.sum_le_sum
          intro t _
          rw [abs_mul]
          calc _ ≤ 1 * B := mul_le_mul (trajProb_abs_le L P hP _ _ t) (hB ω t) (abs_nonneg _)
                zero_le_one
            _ = B := one_mul B
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hGint : Integrable (fun ω => ∑ t, trajProb L P (alg1Policy L P ℓ p ω κ) t * f ω t)
      (tapeMeasure St A K H) := integrable_bdd (hGm.mono (tapeFilt_le κ) le_rfl) hGb
  refine (ae_eq_condExp_of_forall_setIntegral_eq (tapeFilt_le κ) hFint
    (fun S _ _ => hGint.integrableOn) ?_ hGm.aestronglyMeasurable).symm
  intro S hS _
  have hSm : MeasurableSet S := tapeFilt_le κ _ hS
  rw [← integral_indicator hSm, ← integral_indicator hSm]
  have e1 : S.indicator (fun ω => ∑ t, trajProb L P (alg1Policy L P ℓ p ω κ) t * f ω t) =
      fun ω => ∑ t, S.indicator (fun ω => f ω t) ω * trajProb L P (alg1Policy L P ℓ p ω κ) t := by
    funext ω
    by_cases hω : ω ∈ S
    · simp only [Set.indicator_of_mem hω]
      exact Finset.sum_congr rfl (fun t _ => mul_comm _ _)
    · simp [Set.indicator_of_notMem hω]
  have e2 : S.indicator (fun ω => f ω (fun i : Fin (h + 1) => alg1Traj L P ℓ p ω κ i)) =
      fun ω => ∑ t, S.indicator (fun ω => f ω t) ω *
        (if (fun i : Fin (h + 1) => alg1Traj L P ℓ p ω κ i) = t then 1 else 0) := by
    funext ω
    by_cases hω : ω ∈ S
    · simp only [Set.indicator_of_mem hω]
      exact hpt ω
    · simp [Set.indicator_of_notMem hω]
  have hφ : ∀ t, Measurable[tapeFilt St A K H κ] (S.indicator (fun ω => f ω t)) :=
    fun t => (hf t).indicator hS
  have hφb : ∀ t ω, |S.indicator (fun ω => f ω t) ω| ≤ B := by
    intro t ω
    by_cases hω : ω ∈ S
    · rw [Set.indicator_of_mem hω]; exact hB ω t
    · rw [Set.indicator_of_notMem hω, abs_zero]; exact hB0
  rw [e1, e2]
  rw [integral_finsetSum _ (fun t _ => ?_), integral_finsetSum _ (fun t _ => ?_)]
  · exact Finset.sum_congr rfl (fun t _ => (KL L P hP ℓ p κ hκ h hh t _ (hφ t) (hφb t)).symm)
  · refine integrable_bdd (((hφ t).mono (tapeFilt_le κ) le_rfl).mul (hind t)) (B := B)
      (fun ω => ?_)
    rw [abs_mul]
    have : |(if (fun i : Fin (h + 1) => alg1Traj L P ℓ p ω κ i) = t then (1 : ℝ) else 0)| ≤ 1 := by
      split_ifs <;> simp
    calc _ ≤ B * 1 := mul_le_mul (hφb t ω) this (abs_nonneg _) hB0
      _ = B := mul_one B
  · refine integrable_bdd (((hφ t).mono (tapeFilt_le κ) le_rfl).mul
      ((htp t).mono (tapeFilt_le κ) le_rfl)) (B := B) (fun ω => ?_)
    rw [abs_mul]
    calc _ ≤ B * 1 := mul_le_mul (hφb t ω) (trajProb_abs_le L P hP _ _ t) (abs_nonneg _) hB0
      _ = B := mul_one B

end IntroDelayAMDP.TapeAux

open IntroDelayAMDP IntroDelayAMDP.TapeAux MeasureTheory in
theorem solution {St A : Type} [Fintype St] [DecidableEq St] [Fintype A] [Nonempty A]
    {H K : ℕ} (L : LayeredSpace St H) (P : St → A → St → ℝ) (hP : IsTransition L P)
    (ℓ : ℕ → St → A → ℝ) (p : AlgParams) (κ : ℕ) (hκ : κ < K) (h : ℕ) (hh : h < H)
    (f : Tape St A K H → (Fin (h + 1) → St × A) → ℝ)
    (hf : ∀ t, Measurable[tapeFilt St A K H κ] (fun ω => f ω t))
    (hfb : ∃ B : ℝ, ∀ ω t, |f ω t| ≤ B) :
    (tapeMeasure St A K H)[fun ω => f ω (fun i => alg1Traj L P ℓ p ω κ i) | tapeFilt St A K H κ]
      =ᵐ[tapeMeasure St A K H]
        fun ω => ∑ t, trajProb L P (alg1Policy L P ℓ p ω κ) t * f ω t :=
  traj_condExp_main L P hP ℓ p κ hκ h hh f hf hfb
