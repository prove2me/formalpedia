-- Prove2me | solution 1 for ForestPersuasion.Compact.scheme_to_cfeas
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T18:38:40.083439+00:00
-- url     : https://prove2.me/submissions/4e9b1e88-a897-4351-b4fd-8ae64d6b008d

import Definitions.hex_61.hex_70.Def_ForestPersuasion_Compact_LP
import Definitions.hex_81.hex_96.Def_ForestPersuasion_Symmetric_Grid

open scoped NNReal ENNReal
open Classical

namespace ForestPersuasion.SCAux
open ForestPersuasion.Symmetric ForestPersuasion.Compact

section Forest
variable {n : ℕ} (G : Hierarchy n)

theorem mem_desc {i r : Fin n} : r ∈ G.descendants i ↔ Relation.ReflTransGen G.Edge i r := by
  simp [Hierarchy.descendants]

theorem self_mem_desc (i : Fin n) : i ∈ G.descendants i := (mem_desc G).2 Relation.ReflTransGen.refl

theorem desc_trans {i j r : Fin n} (h1 : j ∈ G.descendants i) (h2 : r ∈ G.descendants j) :
    r ∈ G.descendants i :=
  (mem_desc G).2 (((mem_desc G).1 h1).trans ((mem_desc G).1 h2))

theorem desc_comparable {a b r : Fin n} (ha : Relation.ReflTransGen G.Edge a r)
    (hb : Relation.ReflTransGen G.Edge b r) :
    Relation.ReflTransGen G.Edge a b ∨ Relation.ReflTransGen G.Edge b a := by
  induction ha generalizing b with
  | refl => exact Or.inr hb
  | @tail r' r har' hr'r ih =>
    rcases hb.cases_tail with h | ⟨r'', hbr'', hr''r⟩
    · subst h
      exact Or.inl (har'.tail hr'r)
    · have : r'' = r' := by
        unfold Hierarchy.Edge at hr'r hr''r
        rw [hr'r] at hr''r
        exact (Option.some_injective _ hr''r).symm
      subst this
      exact ih hbr''

theorem no_cycle (hv : G.Valid) {j : Fin n} (h : Relation.TransGen G.Edge j j) : False :=
  (hv.transGen).irrefl.irrefl j h

theorem children_disjoint (hv : G.Valid) {j c c' : Fin n} (hc : G.Edge j c) (hc' : G.Edge j c')
    (hne : c ≠ c') : Disjoint (G.descendants c) (G.descendants c') := by
  rw [Finset.disjoint_left]
  intro r h1 h2
  rcases desc_comparable G ((mem_desc G).1 h1) ((mem_desc G).1 h2) with h | h
  · -- c →* c', c ≠ c'
    rcases h.cases_tail with h' | ⟨p, hcp, hpc'⟩
    · exact hne h'.symm
    · have : p = j := by
        unfold Hierarchy.Edge at hpc' hc'
        rw [hc'] at hpc'
        exact (Option.some_injective _ hpc').symm
      subst this
      exact no_cycle G hv (Relation.TransGen.head' hc hcp)
  · rcases h.cases_tail with h' | ⟨p, hcp, hpc'⟩
    · exact hne h'
    · have : p = j := by
        unfold Hierarchy.Edge at hpc' hc
        rw [hc] at hpc'
        exact (Option.some_injective _ hpc').symm
      subst this
      exact no_cycle G hv (Relation.TransGen.head' hc' hcp)

theorem erase_desc_eq (hv : G.Valid) (j : Fin n) :
    (G.descendants j).erase j = (G.children j).biUnion (fun c => G.descendants c) := by
  ext r
  simp only [Finset.mem_erase, Finset.mem_biUnion]
  constructor
  · rintro ⟨hne, hr⟩
    rcases ((mem_desc G).1 hr).cases_head with h | ⟨c, hjc, hcr⟩
    · exact absurd h.symm hne
    · exact ⟨c, by simp [Hierarchy.children, hjc], (mem_desc G).2 hcr⟩
  · rintro ⟨c, hc, hr⟩
    have hjc : G.Edge j c := by simpa [Hierarchy.children] using hc
    refine ⟨?_, (mem_desc G).2 (Relation.ReflTransGen.head hjc ((mem_desc G).1 hr))⟩
    rintro rfl
    exact no_cycle G hv (Relation.TransGen.head' hjc ((mem_desc G).1 hr))

theorem card_desc_filter (c : Fin n) (A : Finset (Fin n)) :
    ((G.descendants c).filter (· ∈ A)).card =
      (((G.descendants c).erase c).filter (· ∈ A)).card + if c ∈ A then 1 else 0 := by
  conv_lhs => rw [← Finset.insert_erase (self_mem_desc G c)]
  rw [Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem]
    simp
  · simp

theorem cnt_child (hv : G.Valid) (j : Fin n) (A : Finset (Fin n)) :
    (((G.descendants j).erase j).filter (· ∈ A)).card =
      ∑ c ∈ G.children j,
        ((((G.descendants c).erase c).filter (· ∈ A)).card + if c ∈ A then 1 else 0) := by
  rw [erase_desc_eq G hv j, Finset.filter_biUnion, Finset.card_biUnion]
  · apply Finset.sum_congr rfl
    intro c _
    exact card_desc_filter G c A
  · intro c hc c' hc' hne
    simp only [Function.onFun]
    exact Finset.disjoint_filter_filter
      (children_disjoint G hv (by simpa [Hierarchy.children] using hc)
        (by simpa [Hierarchy.children] using hc') hne)

theorem exists_root (hv : G.Valid) (r : Fin n) :
    ∃ ρ, G.parent ρ = none ∧ r ∈ G.descendants ρ := by
  refine hv.induction (C := fun r => ∃ ρ, G.parent ρ = none ∧ r ∈ G.descendants ρ) r ?_
  intro x ih
  cases hx : G.parent x with
  | none => exact ⟨x, hx, self_mem_desc G x⟩
  | some p =>
    obtain ⟨ρ, hρ, hp⟩ := ih p hx
    exact ⟨ρ, hρ, desc_trans G hp ((mem_desc G).2 (Relation.ReflTransGen.single hx))⟩

theorem roots_disjoint (hv : G.Valid) {ρ ρ' : Fin n} (h : G.parent ρ = none)
    (h' : G.parent ρ' = none) (hne : ρ ≠ ρ') :
    Disjoint (G.descendants ρ) (G.descendants ρ') := by
  rw [Finset.disjoint_left]
  intro r h1 h2
  rcases desc_comparable G ((mem_desc G).1 h1) ((mem_desc G).1 h2) with hh | hh
  · rcases hh.cases_tail with e | ⟨p, -, hp⟩
    · exact hne e.symm
    · unfold Hierarchy.Edge at hp
      rw [h'] at hp
      exact absurd hp (by simp)
  · rcases hh.cases_tail with e | ⟨p, -, hp⟩
    · exact hne e
    · unfold Hierarchy.Edge at hp
      rw [h] at hp
      exact absurd hp (by simp)

theorem cnt_root (hv : G.Valid) (A : Finset (Fin n)) :
    A.card = ∑ ρ ∈ Finset.univ.filter (fun ρ => G.parent ρ = none),
        ((((G.descendants ρ).erase ρ).filter (· ∈ A)).card + if ρ ∈ A then 1 else 0) := by
  have hU : (Finset.univ : Finset (Fin n)) =
      (Finset.univ.filter (fun ρ => G.parent ρ = none)).biUnion G.descendants := by
    ext r
    simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_filter, true_and, true_iff]
    exact exists_root G hv r
  have hA : A = (Finset.univ : Finset (Fin n)).filter (· ∈ A) := by ext; simp
  conv_lhs => rw [hA, hU]
  rw [Finset.filter_biUnion, Finset.card_biUnion]
  · apply Finset.sum_congr rfl
    intro c _
    exact card_desc_filter G c A
  · intro c hc c' hc' hne
    simp only [Function.onFun]
    exact Finset.disjoint_filter_filter
      (roots_disjoint G hv (by simpa using hc) (by simpa using hc') hne)

end Forest

section Ex
variable {n : ℕ} {M : Type} (μ : ℝ) (σ : Scheme n M)

/-- Mixture expectation `μ E[F(1,·)|ω=1] + (1-μ) E[F(0,·)|ω=0]` in `ℝ≥0∞`. -/
noncomputable def Ex (F : Bool → (Fin n → M) → ℝ≥0∞) : ℝ≥0∞ :=
  ENNReal.ofReal μ * ∑' s, σ true s * F true s +
    ENNReal.ofReal (1 - μ) * ∑' s, σ false s * F false s

theorem Ex_congr {F G : Bool → (Fin n → M) → ℝ≥0∞}
    (h : ∀ w s, σ w s ≠ 0 → F w s = G w s) : Ex μ σ F = Ex μ σ G := by
  unfold Ex
  have : ∀ w, ∑' s, σ w s * F w s = ∑' s, σ w s * G w s := fun w => by
    congr 1
    funext s
    by_cases hs : σ w s = 0
    · simp [hs]
    · rw [h w s hs]
  rw [this true, this false]

theorem Ex_sum {ι : Type*} (T : Finset ι) (F : ι → Bool → (Fin n → M) → ℝ≥0∞) :
    Ex μ σ (fun w s => ∑ k ∈ T, F k w s) = ∑ k ∈ T, Ex μ σ (F k) := by
  unfold Ex
  simp only [Finset.mul_sum]
  rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable),
    Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]

theorem Ex_mul (c : ℝ≥0∞) (F : Bool → (Fin n → M) → ℝ≥0∞) :
    Ex μ σ (fun w s => c * F w s) = c * Ex μ σ F := by
  unfold Ex
  have : ∀ w, ∑' s, σ w s * (c * F w s) = c * ∑' s, σ w s * F w s := fun w => by
    rw [← ENNReal.tsum_mul_left]
    congr 1
    funext s
    ring
  rw [this true, this false]
  ring

theorem Ex_zero : Ex μ σ (fun _ _ => 0) = 0 := by simp [Ex]

theorem Ex_le (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (C : ℝ≥0∞) {F : Bool → (Fin n → M) → ℝ≥0∞}
    (hF : ∀ w s, F w s ≤ C) : Ex μ σ F ≤ C := by
  unfold Ex
  have hb : ∀ w, ∑' s, σ w s * F w s ≤ C := fun w => by
    calc ∑' s, σ w s * F w s ≤ ∑' s, σ w s * C :=
          ENNReal.tsum_le_tsum (fun s => by gcongr; exact hF w s)
      _ = C := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  calc ENNReal.ofReal μ * ∑' s, σ true s * F true s +
        ENNReal.ofReal (1 - μ) * ∑' s, σ false s * F false s
      ≤ ENNReal.ofReal μ * C + ENNReal.ofReal (1 - μ) * C := by
        gcongr
        · exact hb true
        · exact hb false
    _ = C := by
        rw [← add_mul, ← ENNReal.ofReal_add hμ0 (by linarith)]
        simp

theorem Ex_ne_top (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) {F : Bool → (Fin n → M) → ℝ≥0∞}
    (hF : ∀ w s, F w s ≤ 1) : Ex μ σ F ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (Ex_le μ σ hμ0 hμ1 1 hF)

end Ex

section Tower
variable {n : ℕ} {M : Type}

theorem obsMass_le (I : Model n) (σ : Scheme n M) (w : Bool) (i : Fin n)
    (o : Observation I M i) : observationMass I σ w i o ≤ 1 := by
  unfold observationMass
  calc ∑' s, (if observe I i s = o then σ w s else 0) ≤ ∑' s, σ w s :=
        ENNReal.tsum_le_tsum (fun s => by split_ifs <;> simp)
    _ = 1 := PMF.tsum_coe _

theorem tsum_by_obs (I : Model n) (σ : Scheme n M) (w : Bool) (i : Fin n)
    (g : Observation I M i → ℝ≥0∞) :
    ∑' s, σ w s * g (observe I i s) = ∑' o, observationMass I σ w i o * g o := by
  rw [← (Equiv.sigmaFiberEquiv (observe I i)).tsum_eq, ENNReal.tsum_sigma']
  congr 1
  funext o
  have h1 : ∀ x : {s // observe I i s = o},
      σ w ((Equiv.sigmaFiberEquiv (observe I i)) ⟨o, x⟩) *
        g (observe I i ((Equiv.sigmaFiberEquiv (observe I i)) ⟨o, x⟩)) = σ w x.1 * g o := by
    intro x
    simp only [Equiv.sigmaFiberEquiv_apply]
    rw [x.2]
  rw [tsum_congr h1, ENNReal.tsum_mul_right]
  congr 1
  unfold observationMass
  refine (tsum_subtype {s | observe I i s = o} (fun s => σ w s)).trans ?_
  congr 1
  funext s
  simp [Set.indicator_apply]

/-- Tower property: for an event determined by receiver `i`'s observation, the mass of state 1
equals the mixture expectation of the posterior on the event. -/
theorem tower (I : Model n) (σ : Scheme n M) (hμ0 : 0 < I.prior) (hμ1 : I.prior < 1)
    (i : Fin n) (Φ : Observation I M i → ℝ≥0∞) :
    ENNReal.ofReal I.prior * ∑' s, σ true s * Φ (observe I i s) =
      Ex I.prior σ (fun _ s => ENNReal.ofReal (posterior I σ i s) * Φ (observe I i s)) := by
  unfold Ex
  set ψ : Observation I M i → ℝ := fun o =>
    I.prior * (observationMass I σ true i o).toReal /
      (I.prior * (observationMass I σ true i o).toReal +
        (1 - I.prior) * (observationMass I σ false i o).toReal) with hψ
  have hpost : ∀ s, posterior I σ i s = ψ (observe I i s) := fun s => rfl
  simp only [hpost]
  rw [tsum_by_obs I σ true i Φ,
    tsum_by_obs I σ true i (fun o => ENNReal.ofReal (ψ o) * Φ o),
    tsum_by_obs I σ false i (fun o => ENNReal.ofReal (ψ o) * Φ o)]
  rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left,
    ← ENNReal.tsum_add]
  congr 1
  funext o
  set m1 := observationMass I σ true i o
  set m0 := observationMass I σ false i o
  have h1 : m1 ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (obsMass_le I σ true i o)
  have h0 : m0 ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (obsMass_le I σ false i o)
  have key : ENNReal.ofReal I.prior * m1 =
      (ENNReal.ofReal I.prior * m1 + ENNReal.ofReal (1 - I.prior) * m0) * ENNReal.ofReal (ψ o) := by
    rw [← ENNReal.ofReal_toReal h1, ← ENNReal.ofReal_toReal h0]
    have ha : 0 ≤ m1.toReal := ENNReal.toReal_nonneg
    have hb : 0 ≤ m0.toReal := ENNReal.toReal_nonneg
    rw [← ENNReal.ofReal_mul hμ0.le, ← ENNReal.ofReal_mul (by linarith),
      ← ENNReal.ofReal_add (by positivity) (mul_nonneg (by linarith) hb),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    change I.prior * m1.toReal = (I.prior * m1.toReal + (1 - I.prior) * m0.toReal) *
      (I.prior * m1.toReal / (I.prior * m1.toReal + (1 - I.prior) * m0.toReal))
    by_cases hD : I.prior * m1.toReal + (1 - I.prior) * m0.toReal = 0
    · have : I.prior * m1.toReal = 0 := by
        have := mul_nonneg (show (0:ℝ) ≤ 1 - I.prior by linarith) hb
        have := mul_nonneg hμ0.le ha
        linarith
      rw [hD, this]
      simp
    · field_simp
  calc ENNReal.ofReal I.prior * (m1 * Φ o) = (ENNReal.ofReal I.prior * m1) * Φ o := by ring
    _ = _ := by rw [key]; ring

theorem factor {α : Type} [Inhabited α] (I : Model n) (i : Fin n) (F : (Fin n → M) → α)
    (h : ∀ s s', observe I i s = observe I i s' → F s = F s') :
    ∃ Φ : Observation I M i → α, ∀ s, F s = Φ (observe I i s) := by
  refine ⟨fun o => if hx : ∃ s, observe I i s = o then F hx.choose else default, fun s => ?_⟩
  have hx : ∃ s', observe I i s' = observe I i s := ⟨s, rfl⟩
  simp only [hx, dif_pos]
  exact h _ _ hx.choose_spec.symm

theorem tower' (I : Model n) (σ : Scheme n M) (hμ0 : 0 < I.prior) (hμ1 : I.prior < 1)
    (i : Fin n) (H : (Fin n → M) → ℝ≥0∞)
    (h : ∀ s s', observe I i s = observe I i s' → H s = H s') :
    ENNReal.ofReal I.prior * ∑' s, σ true s * H s =
      Ex I.prior σ (fun _ s => ENNReal.ofReal (posterior I σ i s) * H s) := by
  obtain ⟨Φ, hΦ⟩ := factor I i H h
  simp only [hΦ]
  exact tower I σ hμ0 hμ1 i Φ

theorem obs_desc (I : Model n) {j r : Fin n} (hr : r ∈ I.hierarchy.descendants j)
    {s s' : Fin n → M} (h : observe I j s = observe I j s') : observe I r s = observe I r s' := by
  funext k
  have := congrFun h ⟨k.val, desc_trans I.hierarchy hr k.2⟩
  simpa [observe] using this

theorem post_det (I : Model n) (σ : Scheme n M) (r : Fin n) {s s' : Fin n → M}
    (h : observe I r s = observe I r s') : posterior I σ r s = posterior I σ r s' := by
  simp only [posterior, h]

end Tower

end ForestPersuasion.SCAux


open scoped NNReal ENNReal
open Classical

namespace ForestPersuasion.SCAux
open ForestPersuasion.Symmetric ForestPersuasion.Compact

section States
variable (R : RawInstance) {M : Type} (σ : Scheme R.n M)

noncomputable def gidx (p : ℝ) : Fin (R.n + 2) :=
  if h : ∃ g, Compact.tau R g = p then h.choose else 0

noncomputable def Aset (s : Fin R.n → M) : Finset (Fin R.n) := adopters R.model σ s

noncomputable def kap (ξ : Fin R.n) (s : Fin R.n → M) : ℕ :=
  (((R.model.hierarchy.descendants ξ).erase ξ).filter (· ∈ Aset R σ s)).card

theorem kap_lt (ξ : Fin R.n) (s : Fin R.n → M) : kap R σ ξ s < R.n + 1 := by
  unfold kap
  have := Finset.card_le_univ (((R.model.hierarchy.descendants ξ).erase ξ).filter (· ∈ Aset R σ s))
  simp only [Fintype.card_fin] at this
  omega

theorem card_lt (A : Finset (Fin R.n)) : A.card < R.n + 1 := by
  have := Finset.card_le_univ A
  simp only [Fintype.card_fin] at this
  omega

noncomputable def RS (ξ : Fin R.n) (s : Fin R.n → M) : St R.n :=
  (gidx R (posterior R.model σ ξ s), ⟨kap R σ ξ s, kap_lt R σ ξ s⟩)

noncomputable def rootS (w : Bool) (s : Fin R.n → M) : St R.n :=
  (if w then 1 else 0, ⟨(Aset R σ s).card, card_lt R _⟩)

noncomputable def S (j : Fin (R.n + 1)) (w : Bool) (s : Fin R.n → M) : St R.n :=
  if h : j.val < R.n then RS R σ ⟨j.val, h⟩ s else rootS R σ w s

noncomputable def bet (i : Fin R.n) (s : Fin R.n → M) : ℕ :=
  kap R σ i s + if i ∈ Aset R σ s then 1 else 0

noncomputable def C (j ξ : Fin (R.n + 1)) (s : Fin R.n → M) : ℕ :=
  ∑ i : Fin R.n, if i.val < ξ.val ∧ parentNode R i = j then bet R σ i s else 0

theorem S_castSucc (q : Fin R.n) (w : Bool) (s : Fin R.n → M) :
    S R σ q.castSucc w s = RS R σ q s := by
  simp [S]

theorem S_last (w : Bool) (s : Fin R.n → M) : S R σ (Fin.last R.n) w s = rootS R σ w s := by
  simp [S]

theorem C_zero (j : Fin (R.n + 1)) (s : Fin R.n → M) : C R σ j 0 s = 0 := by
  simp [C]

theorem C_succ (j : Fin (R.n + 1)) (ξ : Fin R.n) (s : Fin R.n → M) :
    C R σ j ξ.succ s = C R σ j ξ.castSucc s + if parentNode R ξ = j then bet R σ ξ s else 0 := by
  unfold C
  have h : ∀ i : Fin R.n, (if i.val < (ξ.succ : Fin (R.n+1)).val ∧ parentNode R i = j
      then bet R σ i s else 0) =
      (if i.val < (ξ.castSucc : Fin (R.n+1)).val ∧ parentNode R i = j then bet R σ i s else 0) +
      (if i = ξ then (if parentNode R ξ = j then bet R σ ξ s else 0) else 0) := by
    intro i
    simp only [Fin.val_succ, Fin.val_castSucc]
    by_cases hi : i = ξ
    · subst hi; simp
    · have : i.val ≠ ξ.val := fun h => hi (Fin.ext h)
      have e : (i.val < ξ.val + 1) ↔ i.val < ξ.val := by omega
      simp [hi, e]
  rw [Finset.sum_congr rfl (fun i _ => h i), Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp

theorem parentNode_castSucc_iff (i q : Fin R.n) :
    parentNode R i = q.castSucc ↔ R.parent i = some q := by
  unfold parentNode
  cases h : R.parent i with
  | none =>
    simp only [reduceCtorEq, iff_false]
    intro h'
    have := congrArg Fin.val h'
    simp at this
    omega
  | some p =>
    simp only [Option.some.injEq]
    constructor
    · intro h'; exact Fin.castSucc_injective _ h'
    · intro h'; rw [h']

theorem parentNode_last_iff (i : Fin R.n) :
    parentNode R i = Fin.last R.n ↔ R.parent i = none := by
  unfold parentNode
  cases h : R.parent i with
  | none => simp
  | some p =>
    simp only [reduceCtorEq, iff_false]
    intro h'
    have := congrArg Fin.val h'
    simp at this
    omega

theorem C_last (hv : R.model.hierarchy.Valid) (j : Fin (R.n + 1)) (w : Bool) (s : Fin R.n → M) :
    C R σ j (Fin.last R.n) s = (S R σ j w s).2.val := by
  unfold C
  simp only [Fin.val_last, Fin.is_lt, true_and]
  rcases Fin.eq_castSucc_or_eq_last j with ⟨q, rfl⟩ | rfl
  · rw [S_castSucc]
    simp only [RS]
    unfold kap
    rw [cnt_child _ hv q (Aset R σ s)]
    rw [← Finset.sum_filter]
    apply Finset.sum_congr
    · ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Hierarchy.children]
      rw [parentNode_castSucc_iff]
      rfl
    · intro i _
      rfl
  · rw [S_last]
    simp only [rootS]
    rw [cnt_root _ hv (Aset R σ s)]
    rw [← Finset.sum_filter]
    apply Finset.sum_congr
    · ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [parentNode_last_iff]
      rfl
    · intro i _
      rfl

theorem C_le_last (j ξ : Fin (R.n + 1)) (s : Fin R.n → M) :
    C R σ j ξ s ≤ C R σ j (Fin.last R.n) s := by
  unfold C
  apply Finset.sum_le_sum
  intro i _
  have : i.val < (Fin.last R.n).val := by simp
  split_ifs with h1 h2 <;> first | exact le_rfl | exact Nat.zero_le _ | exact absurd ⟨this, h1.2⟩ h2

theorem C_le (hv : R.model.hierarchy.Valid) (j ξ : Fin (R.n + 1)) (s : Fin R.n → M) :
    C R σ j ξ s ≤ R.n := by
  have h1 := C_le_last R σ j ξ s
  rw [C_last R σ hv j true s] at h1
  have := (S R σ j true s).2.isLt
  omega

end States

section Support
variable (R : RawInstance)

theorem thr_eq (i : Fin R.n) : threshold R.model i = (thr R i : ℝ) := by
  simp only [threshold, thr, RawInstance.model]
  push_cast
  rfl

theorem tau_of_mem (p : ℝ) (hp : p ∈ theta R.model) : ∃ g, Compact.tau R g = p := by
  simp only [theta, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hp
  rcases hp with rfl | rfl | ⟨i, rfl⟩
  · exact ⟨0, by simp [Compact.tau]⟩
  · exact ⟨1, by simp [Compact.tau]⟩
  · refine ⟨⟨i.val + 2, by omega⟩, ?_⟩
    simp only [Compact.tau]
    rw [dif_neg (by simp), thr_eq]
    have e : (⟨i.val + 2 - 2, by omega⟩ : Fin R.n) = i := Fin.ext (by simp)
    rw [e]

theorem tau_gidx (p : ℝ) (hp : p ∈ theta R.model) : Compact.tau R (gidx R p) = p := by
  have h := tau_of_mem R p hp
  simp only [gidx, dif_pos h]
  exact h.choose_spec

theorem ab_pos (hR : R.model.Valid) (i : Fin R.n) :
    0 ≤ R.model.receiverUtility i true true - R.model.receiverUtility i true false ∧
    0 < R.model.receiverUtility i false false - R.model.receiverUtility i false true := by
  obtain ⟨h1, h2⟩ := hR.2.2.2 i
  exact ⟨h1, by linarith⟩

theorem thr_nonneg (hR : R.model.Valid) (i : Fin R.n) : (0:ℝ) ≤ (thr R i : ℝ) := by
  rw [← thr_eq]
  obtain ⟨ha, hb⟩ := ab_pos R hR i
  simp only [threshold]
  positivity

theorem tau_nonneg (hR : R.model.Valid) (g : Fin (R.n + 2)) : 0 ≤ Compact.tau R g := by
  simp only [Compact.tau]
  split_ifs
  · exact le_rfl
  · exact zero_le_one
  · exact thr_nonneg R hR _

theorem adopts_iff (hR : R.model.Valid) (i : Fin R.n) (p : ℝ) :
    adopts R.model i p ↔ threshold R.model i ≤ p := by
  obtain ⟨ha, hb⟩ := ab_pos R hR i
  set a := R.model.receiverUtility i true true - R.model.receiverUtility i true false with hadef
  set b := R.model.receiverUtility i false false - R.model.receiverUtility i false true with hbdef
  have hab : 0 < a + b := by linarith
  simp only [adopts, threshold]
  rw [← hadef, ← hbdef, div_le_iff₀ hab]
  constructor
  · intro h; nlinarith
  · intro h; nlinarith

end Support

end ForestPersuasion.SCAux


open scoped NNReal ENNReal
open Classical

namespace ForestPersuasion.SCAux
open ForestPersuasion.Symmetric ForestPersuasion.Compact

section Gen
variable {n : ℕ} {M : Type} (μ : ℝ) (σ : Scheme n M)

theorem ind_le_one (P : Prop) : (if P then (1:ℝ≥0∞) else 0) ≤ 1 := by split_ifs <;> simp

theorem toReal_ssum {α : Type} [Fintype α] (F : α → Bool → (Fin n → M) → ℝ≥0∞)
    (hF : ∀ c, Ex μ σ (F c) ≠ ⊤) :
    ∑ c, (Ex μ σ (F c)).toReal = (Ex μ σ (fun w s => ∑ c, F c w s)).toReal := by
  rw [Ex_sum, ENNReal.toReal_sum (fun c _ => hF c)]

theorem toReal_dsum {α β : Type} [Fintype α] [Fintype β]
    (F : α → β → Bool → (Fin n → M) → ℝ≥0∞) (hF : ∀ c b, Ex μ σ (F c b) ≠ ⊤) :
    ∑ c, ∑ b, (Ex μ σ (F c b)).toReal = (Ex μ σ (fun w s => ∑ c, ∑ b, F c b w s)).toReal := by
  have h1 : ∀ c, ∑ b, (Ex μ σ (F c b)).toReal = (Ex μ σ (fun w s => ∑ b, F c b w s)).toReal :=
    fun c => toReal_ssum μ σ (F c) (hF c)
  rw [Finset.sum_congr rfl (fun c _ => h1 c)]
  apply toReal_ssum μ σ (fun c w s => ∑ b, F c b w s)
  intro c
  rw [Ex_sum]
  exact ENNReal.sum_ne_top.2 (fun b _ => hF c b)

theorem dsum_single {α β : Type} [Fintype α] [Fintype β] (c0 : α) (b0 : β) (g : α → β → ℝ≥0∞)
    (h : ∀ c b, (c ≠ c0 ∨ b ≠ b0) → g c b = 0) : ∑ c, ∑ b, g c b = g c0 b0 := by
  rw [Finset.sum_eq_single c0 (fun c _ hc => Finset.sum_eq_zero (fun b _ => h c b (Or.inl hc)))
    (by simp)]
  rw [Finset.sum_eq_single b0 (fun b _ hb => h c0 b (Or.inr hb)) (by simp)]

theorem tsum_le_C (w : Bool) (C : ℝ≥0∞) {F : (Fin n → M) → ℝ≥0∞} (hF : ∀ s, F s ≤ C) :
    ∑' s, σ w s * F s ≤ C := by
  calc ∑' s, σ w s * F s ≤ ∑' s, σ w s * C :=
        ENNReal.tsum_le_tsum (fun s => by gcongr; exact hF s)
    _ = C := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

end Gen

section Main
variable (R : RawInstance) {M : Type} (σ : Scheme R.n M)

noncomputable def Wf (j ξ : Fin (R.n + 1)) (a : St R.n) (c : Fin (R.n + 1)) : ℝ :=
  (Ex R.model.prior σ (fun w s => if S R σ j w s = a ∧ C R σ j ξ s = c.val then 1 else 0)).toReal

noncomputable def Yf (j : Fin (R.n + 1)) (ξ : Fin R.n) (a : St R.n) (c : Fin (R.n + 1))
    (b : St R.n) : ℝ :=
  if parentNode R ξ = j then
    (Ex R.model.prior σ (fun w s =>
      if S R σ j w s = a ∧ C R σ j ξ.castSucc s = c.val ∧ RS R σ ξ s = b then 1 else 0)).toReal
  else 0

variable (hR : R.model.Valid)
include hR

theorem exI_ne_top (P : Bool → (Fin R.n → M) → Prop) :
    Ex R.model.prior σ (fun w s => if P w s then 1 else 0) ≠ ⊤ :=
  Ex_ne_top _ σ hR.2.1.le hR.2.2.1.le (fun w s => ind_le_one _)

theorem RS_det (ξ : Fin R.n) {s s' : Fin R.n → M}
    (h : observe R.model ξ s = observe R.model ξ s') : RS R σ ξ s = RS R σ ξ s' := by
  have hp := post_det R.model σ ξ h
  have hk : ((R.model.hierarchy.descendants ξ).erase ξ).filter (· ∈ Aset R σ s) =
      ((R.model.hierarchy.descendants ξ).erase ξ).filter (· ∈ Aset R σ s') := by
    apply Finset.filter_congr
    intro r hr
    have hr' : r ∈ R.model.hierarchy.descendants ξ := Finset.mem_of_mem_erase hr
    have := post_det R.model σ r (obs_desc R.model hr' h)
    simp [Aset, adopters, this]
  refine Prod.ext ?_ (Fin.ext ?_)
  · simp only [RS, hp]
  · show kap R σ ξ s = kap R σ ξ s'
    unfold kap
    rw [hk]

variable (hσ : GridSupported R.model σ)
include hσ

theorem post_tau {w : Bool} {s : Fin R.n → M} (hs : σ w s ≠ 0) (i : Fin R.n) :
    Compact.tau R (RS R σ i s).1 = posterior R.model σ i s :=
  tau_gidx R _ (hσ w s hs i)

theorem bet_eq {w : Bool} {s : Fin R.n → M} (hs : σ w s ≠ 0) (ξ : Fin R.n) :
    bet R σ ξ s = beta R ξ (RS R σ ξ s) := by
  unfold bet beta
  have h1 : (RS R σ ξ s).2.val = kap R σ ξ s := rfl
  rw [h1]
  congr 1
  rw [post_tau R σ hR hσ hs ξ, ← thr_eq]
  have : ξ ∈ Aset R σ s ↔ threshold R.model ξ ≤ posterior R.model σ ξ s := by
    simp [Aset, adopters, adopts_iff R hR]
  by_cases h : threshold R.model ξ ≤ posterior R.model σ ξ s
  · simp [this.2 h, h]
  · have h' : ξ ∉ Aset R σ s := fun h' => h (this.1 h')
    simp [h, h']

theorem r_start (j : Fin (R.n + 1)) (a : St R.n) (c : Fin (R.n + 1)) (hc : c ≠ 0) :
    Wf R σ j 0 a c = 0 := by
  unfold Wf
  have h0 : (0:ℕ) ≠ c.val := fun h => hc (Fin.ext h.symm)
  have : (fun w s => if S R σ j w s = a ∧ C R σ j 0 s = c.val then (1:ℝ≥0∞) else 0) =
      fun _ _ => 0 := by
    funext w s
    rw [C_zero]
    simp [h0]
  rw [this, Ex_zero]
  rfl

theorem r_finish (j : Fin (R.n + 1)) (a : St R.n) (c : Fin (R.n + 1)) :
    Wf R σ j (Fin.last R.n) a c = if c = a.2 then Wf R σ j 0 a 0 else 0 := by
  unfold Wf
  split_ifs with hc
  · congr 2
    funext w s
    rw [C_last R σ hR.1 j w s, C_zero]
    subst hc
    by_cases h : S R σ j w s = a
    · simp [h]
    · simp [h]
  · have hc' : a.2.val ≠ c.val := fun e => hc (Fin.ext e.symm)
    have : (fun w s => if S R σ j w s = a ∧ C R σ j (Fin.last R.n) s = c.val then (1:ℝ≥0∞)
        else 0) = fun _ _ => 0 := by
      funext w s
      rw [C_last R σ hR.1 j w s]
      by_cases h : S R σ j w s = a
      · simp [h, hc']
      · simp [h]
    rw [this, Ex_zero]
    rfl

theorem r_out (j : Fin (R.n + 1)) (ξ : Fin R.n) (a : St R.n) (c : Fin (R.n + 1))
    (hj : parentNode R ξ = j) : ∑ b, Yf R σ j ξ a c b = Wf R σ j ξ.castSucc a c := by
  unfold Yf Wf
  simp only [if_pos hj]
  refine (toReal_ssum _ σ _ (fun b => ?_)).trans ?_
  · exact Ex_ne_top _ σ hR.2.1.le hR.2.2.1.le (fun w s => by split_ifs <;> simp)
  congr 2
  funext w s
  by_cases h1 : S R σ j w s = a
  · by_cases h2 : C R σ j ξ.castSucc s = c.val
    · simp [h1, h2]
    · simp [h1, h2]
  · simp [h1]

theorem r_skip (j : Fin (R.n + 1)) (ξ : Fin R.n) (a : St R.n) (c : Fin (R.n + 1))
    (hj : parentNode R ξ ≠ j) : Wf R σ j ξ.succ a c = Wf R σ j ξ.castSucc a c := by
  unfold Wf
  congr 2
  funext w s
  rw [C_succ, if_neg hj, add_zero]

theorem r_inn (j : Fin (R.n + 1)) (ξ : Fin R.n) (a : St R.n) (c' : Fin (R.n + 1))
    (hj : parentNode R ξ = j) :
    Wf R σ j ξ.succ a c' = ∑ c, ∑ b,
      if c.val + beta R ξ b = c'.val then Yf R σ j ξ a c b else 0 := by
  have e1 : ∀ c b, (if c.val + beta R ξ b = c'.val then Yf R σ j ξ a c b else 0) =
      (Ex R.model.prior σ (fun w s => if (S R σ j w s = a ∧ C R σ j ξ.castSucc s = c.val ∧
        RS R σ ξ s = b) ∧ c.val + beta R ξ b = c'.val then 1 else 0)).toReal := by
    intro c b
    unfold Yf
    rw [if_pos hj]
    split_ifs with h
    · simp only [h, and_true]
    · have : (fun w s => if (S R σ j w s = a ∧ C R σ j ξ.castSucc s = c.val ∧
          RS R σ ξ s = b) ∧ c.val + beta R ξ b = c'.val then (1:ℝ≥0∞) else 0) =
          fun _ _ => 0 := by
        funext w s; simp [h]
      rw [this, Ex_zero]
      rfl
  rw [Finset.sum_congr rfl (fun c _ => Finset.sum_congr rfl (fun b _ => e1 c b))]
  refine Eq.trans ?_ (toReal_dsum _ σ _ (fun c b => ?_)).symm
  rotate_left
  · exact Ex_ne_top _ σ hR.2.1.le hR.2.2.1.le (fun w s => by split_ifs <;> simp)
  unfold Wf
  congr 1
  apply Ex_congr
  intro w s hs
  have hle := C_le R σ hR.1 j ξ.castSucc s
  rw [dsum_single (⟨C R σ j ξ.castSucc s, by omega⟩ : Fin (R.n + 1)) (RS R σ ξ s)]
  · rw [C_succ, if_pos hj, bet_eq R σ hR hσ hs ξ]
    by_cases h1 : S R σ j w s = a
    · simp [h1]
    · simp [h1]
  · intro c b hcb
    rcases hcb with hc | hb
    · have : C R σ j ξ.castSucc s ≠ c.val := fun e => hc (Fin.ext e.symm)
      simp [this]
    · have : RS R σ ξ s ≠ b := fun e => hb e.symm
      simp [this]

theorem r_ovf (j : Fin (R.n + 1)) (ξ : Fin R.n) (a : St R.n) (c : Fin (R.n + 1)) (b : St R.n)
    (hj : parentNode R ξ = j) (hb : R.n < c.val + beta R ξ b) : Yf R σ j ξ a c b = 0 := by
  unfold Yf
  rw [if_pos hj]
  rw [Ex_congr _ σ (G := fun _ _ => 0), Ex_zero]
  · rfl
  intro w s hs
  split_ifs with h
  · exfalso
    have := C_le R σ hR.1 j ξ.succ s
    rw [C_succ, if_pos hj, bet_eq R σ hR hσ hs ξ, h.2.1, h.2.2] at this
    omega
  · rfl

theorem sumY (ξ : Fin R.n) (b : St R.n) :
    ∑ a, ∑ c, Yf R σ (parentNode R ξ) ξ a c b =
      (Ex R.model.prior σ (fun w s => if RS R σ ξ s = b then 1 else 0)).toReal := by
  unfold Yf
  simp only [if_true]
  refine (toReal_dsum _ σ _ (fun c b => ?_)).trans ?_
  · exact Ex_ne_top _ σ hR.2.1.le hR.2.2.1.le (fun w s => by split_ifs <;> simp)
  congr 2
  funext w s
  have hle := C_le R σ hR.1 (parentNode R ξ) ξ.castSucc s
  rw [dsum_single (S R σ (parentNode R ξ) w s)
    (⟨C R σ (parentNode R ξ) ξ.castSucc s, by omega⟩ : Fin (R.n + 1))]
  · simp
  · intro c b' hcb
    rcases hcb with hc | hb
    · have : S R σ (parentNode R ξ) w s ≠ c := fun e => hc e.symm
      simp [this]
    · have : C R σ (parentNode R ξ) ξ.castSucc s ≠ b'.val := fun e => hb (Fin.ext e.symm)
      simp [this]

theorem r_law (ξ : Fin R.n) (b : St R.n) :
    Wf R σ ξ.castSucc 0 b 0 = ∑ a, ∑ c, Yf R σ (parentNode R ξ) ξ a c b := by
  rw [sumY R σ hR hσ]
  unfold Wf
  congr 2
  funext w s
  rw [S_castSucc, C_zero]
  simp

theorem tau_one : Compact.tau R 1 = 1 := by simp [Compact.tau]

theorem tau_zero : Compact.tau R 0 = 0 := by simp [Compact.tau]

theorem key_mart (ξ : Fin R.n) (b : St R.n) :
    Ex R.model.prior σ (fun w s => ENNReal.ofReal (Compact.tau R (S R σ (parentNode R ξ) w s).1) *
      (if RS R σ ξ s = b then 1 else 0)) =
    ENNReal.ofReal (Compact.tau R b.1) *
      Ex R.model.prior σ (fun w s => if RS R σ ξ s = b then 1 else 0) := by
  set H : (Fin R.n → M) → ℝ≥0∞ := fun s => if RS R σ ξ s = b then 1 else 0 with hH
  have hdetξ : ∀ s s', observe R.model ξ s = observe R.model ξ s' → H s = H s' := by
    intro s s' h
    simp only [hH, RS_det R σ hR ξ h]
  have hB : ENNReal.ofReal R.model.prior * ∑' s, σ true s * H s =
      ENNReal.ofReal (Compact.tau R b.1) * Ex R.model.prior σ (fun _ s => H s) := by
    rw [tower' R.model σ hR.2.1 hR.2.2.1 ξ H hdetξ, ← Ex_mul]
    apply Ex_congr
    intro w s hs
    simp only [hH]
    split_ifs with h
    · rw [← post_tau R σ hR hσ hs ξ, h]
    · simp
  rw [← hB]
  rcases hp : R.parent ξ with _ | q
  · have : parentNode R ξ = Fin.last R.n := (parentNode_last_iff R ξ).2 hp
    rw [this]
    simp only [S_last, rootS]
    unfold Ex
    simp [hH, tau_one R σ hR hσ, tau_zero R σ hR hσ]
  · have : parentNode R ξ = q.castSucc := (parentNode_castSucc_iff R ξ q).2 hp
    have hξq : ξ ∈ R.model.hierarchy.descendants q :=
      (mem_desc _).2 (Relation.ReflTransGen.single (show R.model.hierarchy.Edge q ξ from hp))
    rw [this]
    simp only [S_castSucc]
    rw [tower' R.model σ hR.2.1 hR.2.2.1 q H (fun s s' h => hdetξ s s' (obs_desc R.model hξq h))]
    apply Ex_congr
    intro w s hs
    rw [post_tau R σ hR hσ hs q]

theorem r_mart (ξ : Fin R.n) (b : St R.n) :
    ∑ a, ∑ c, (Compact.tau R a.1 - Compact.tau R b.1) * Yf R σ (parentNode R ξ) ξ a c b = 0 := by
  have h1 : ∑ a, ∑ c, (Compact.tau R a.1 - Compact.tau R b.1) * Yf R σ (parentNode R ξ) ξ a c b =
      ∑ a, ∑ c, Compact.tau R a.1 * Yf R σ (parentNode R ξ) ξ a c b -
        Compact.tau R b.1 * ∑ a, ∑ c, Yf R σ (parentNode R ξ) ξ a c b := by
    simp only [sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
  rw [h1, sumY R σ hR hσ]
  have h2 : ∑ a, ∑ c, Compact.tau R a.1 * Yf R σ (parentNode R ξ) ξ a c b =
      (Ex R.model.prior σ (fun w s =>
        ENNReal.ofReal (Compact.tau R (S R σ (parentNode R ξ) w s).1) *
          (if RS R σ ξ s = b then 1 else 0))).toReal := by
    have e : ∀ a c, Compact.tau R a.1 * Yf R σ (parentNode R ξ) ξ a c b =
        (Ex R.model.prior σ (fun w s => ENNReal.ofReal (Compact.tau R a.1) *
          (if S R σ (parentNode R ξ) w s = a ∧ C R σ (parentNode R ξ) ξ.castSucc s = c.val ∧
            RS R σ ξ s = b then 1 else 0))).toReal := by
      intro a c
      unfold Yf
      rw [if_pos rfl, Ex_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (tau_nonneg R hR _)]
    rw [Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun c _ => e a c))]
    refine (toReal_dsum _ σ _ (fun a c => ?_)).trans ?_
    · rw [Ex_mul]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (Ex_ne_top _ σ hR.2.1.le hR.2.2.1.le (fun w s => by split_ifs <;> simp))
    congr 2
    funext w s
    have hle := C_le R σ hR.1 (parentNode R ξ) ξ.castSucc s
    rw [dsum_single (S R σ (parentNode R ξ) w s)
      (⟨C R σ (parentNode R ξ) ξ.castSucc s, by omega⟩ : Fin (R.n + 1))]
    · simp
    · intro c b' hcb
      rcases hcb with hc | hb
      · have : S R σ (parentNode R ξ) w s ≠ c := fun e => hc e.symm
        simp [this]
      · have : C R σ (parentNode R ξ) ξ.castSucc s ≠ b'.val := fun e => hb (Fin.ext e.symm)
        simp [this]
  rw [h2, key_mart R σ hR hσ, ENNReal.toReal_mul, ENNReal.toReal_ofReal (tau_nonneg R hR _)]
  ring

theorem r_rootGrid (a : St R.n) (ha : 2 ≤ a.1.val) : Wf R σ (Fin.last R.n) 0 a 0 = 0 := by
  unfold Wf
  have : (fun w s => if S R σ (Fin.last R.n) w s = a ∧
      C R σ (Fin.last R.n) 0 s = (0 : Fin (R.n + 1)).val then (1:ℝ≥0∞) else 0) =
      fun _ _ => 0 := by
    funext w s
    rw [if_neg]
    rintro ⟨h, -⟩
    rw [S_last] at h
    rw [← h] at ha
    cases w <;> simp [rootS] at ha
  rw [this, Ex_zero]
  rfl

theorem r_prior1 : ∑ κ, Wf R σ (Fin.last R.n) 0 (1, κ) 0 = (R.prior : ℝ) := by
  unfold Wf
  refine (toReal_ssum _ σ _ (fun κ => ?_)).trans ?_
  · exact Ex_ne_top _ σ hR.2.1.le hR.2.2.1.le (fun w s => by split_ifs <;> simp)
  have : (fun w s => ∑ κ, if S R σ (Fin.last R.n) w s = (1, κ) ∧
      C R σ (Fin.last R.n) 0 s = (0 : Fin (R.n + 1)).val then (1:ℝ≥0∞) else 0) =
      fun w _ => if w = true then 1 else 0 := by
    funext w s
    rw [S_last, C_zero]
    rw [Finset.sum_eq_single (⟨(Aset R σ s).card, card_lt R _⟩ : Fin (R.n + 1))]
    · cases w <;> simp [rootS]
    · intro κ _ hκ
      cases w <;> simp [rootS, Prod.ext_iff, Ne.symm hκ]
    · simp
  rw [this]
  unfold Ex
  simp [ENNReal.toReal_ofReal hR.2.1.le]
  rfl

theorem r_prior0 : ∑ κ, Wf R σ (Fin.last R.n) 0 (0, κ) 0 = 1 - (R.prior : ℝ) := by
  unfold Wf
  refine (toReal_ssum _ σ _ (fun κ => ?_)).trans ?_
  · exact Ex_ne_top _ σ hR.2.1.le hR.2.2.1.le (fun w s => by split_ifs <;> simp)
  have : (fun w s => ∑ κ, if S R σ (Fin.last R.n) w s = (0, κ) ∧
      C R σ (Fin.last R.n) 0 s = (0 : Fin (R.n + 1)).val then (1:ℝ≥0∞) else 0) =
      fun w _ => if w = false then 1 else 0 := by
    funext w s
    rw [S_last, C_zero]
    rw [Finset.sum_eq_single (⟨(Aset R σ s).card, card_lt R _⟩ : Fin (R.n + 1))]
    · cases w <;> simp [rootS]
    · intro κ _ hκ
      cases w <;> simp [rootS, Prod.ext_iff, Ne.symm hκ]
    · simp
  rw [this]
  unfold Ex
  have h1 : (0:ℝ) ≤ 1 - R.model.prior := by linarith [hR.2.2.1]
  simp [ENNReal.toReal_ofReal h1]
  rfl

theorem r_val (u : SenderUtility R.n)
    (hu : ∀ S : Finset (Fin R.n), (u S : ℝ) = ((R.senderUtility ⟨S.card, card_lt R S⟩ : ℚ) : ℝ))
    (hf : ∀ k, 0 ≤ R.senderUtility k) :
    value R.model u σ = ∑ a : St R.n, ((R.senderUtility a.2 : ℚ) : ℝ) * Wf R σ (Fin.last R.n) 0 a 0 := by
  have hf' : ∀ k, (0:ℝ) ≤ ((R.senderUtility k : ℚ) : ℝ) := fun k => by exact_mod_cast hf k
  have e : ∀ a : St R.n, ((R.senderUtility a.2 : ℚ) : ℝ) * Wf R σ (Fin.last R.n) 0 a 0 =
      (Ex R.model.prior σ (fun w s => ENNReal.ofReal ((R.senderUtility a.2 : ℚ) : ℝ) *
        (if S R σ (Fin.last R.n) w s = a ∧ C R σ (Fin.last R.n) 0 s = (0 : Fin (R.n + 1)).val
          then 1 else 0))).toReal := by
    intro a
    unfold Wf
    rw [Ex_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (hf' _)]
  rw [Finset.sum_congr rfl (fun a _ => e a)]
  refine Eq.trans ?_ (toReal_ssum _ σ _ (fun a => ?_)).symm
  rotate_left
  · rw [Ex_mul]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (Ex_ne_top _ σ hR.2.1.le hR.2.2.1.le (fun w s => by split_ifs <;> simp))
  have hpt : ∀ w s, (∑ a : St R.n, ENNReal.ofReal ((R.senderUtility a.2 : ℚ) : ℝ) *
        (if S R σ (Fin.last R.n) w s = a ∧ C R σ (Fin.last R.n) 0 s = (0 : Fin (R.n + 1)).val
          then (1:ℝ≥0∞) else 0)) = (u (adopters R.model σ s) : ℝ≥0∞) := by
    intro w s
    rw [S_last, C_zero, Finset.sum_eq_single (rootS R σ w s)]
    · simp only [and_self, if_true, Fin.val_zero, mul_one, true_and]
      rw [← ENNReal.ofReal_coe_nnreal, hu]
      rfl
    · intro a _ ha
      have : rootS R σ w s ≠ a := fun e => ha e.symm
      simp [this]
    · simp
  have hfun : (fun w s => ∑ a : St R.n, ENNReal.ofReal ((R.senderUtility a.2 : ℚ) : ℝ) *
        (if S R σ (Fin.last R.n) w s = a ∧ C R σ (Fin.last R.n) 0 s = (0 : Fin (R.n + 1)).val
          then (1:ℝ≥0∞) else 0)) = fun w s => (u (adopters R.model σ s) : ℝ≥0∞) := by
    funext w s
    exact hpt w s
  rw [hfun]
  set Cb : ℝ≥0∞ := ∑ k : Fin (R.n + 1), ENNReal.ofReal ((R.senderUtility k : ℚ) : ℝ) with hCb
  have hCb_ne : Cb ≠ ⊤ := ENNReal.sum_ne_top.2 (fun k _ => ENNReal.ofReal_ne_top)
  have hbound : ∀ s, (u (adopters R.model σ s) : ℝ≥0∞) ≤ Cb := by
    intro s
    rw [← ENNReal.ofReal_coe_nnreal, hu]
    exact Finset.single_le_sum (f := fun k : Fin (R.n + 1) =>
      ENNReal.ofReal ((R.senderUtility k : ℚ) : ℝ)) (fun _ _ => bot_le) (Finset.mem_univ _)
  have hT : ∀ w, ∑' s, σ w s * (u (adopters R.model σ s) : ℝ≥0∞) ≠ ⊤ := fun w =>
    ne_top_of_le_ne_top hCb_ne (tsum_le_C σ w Cb hbound)
  have h1 : (0:ℝ) ≤ 1 - R.model.prior := by linarith [hR.2.2.1]
  unfold Ex value stateValue
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hT true))
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hT false)),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hR.2.1.le,
    ENNReal.toReal_ofReal h1]

end Main

theorem main (I : Instance) {M : Type} (σ : Scheme I.val.n M)
    (hσ : GridSupported I.val.model σ) :
    CFeas I.val (value I.val.model I.utility σ) (Wf I.val σ) (Yf I.val σ) := by
  have hR : I.val.model.Valid := I.property.1
  have hval := r_val I.val σ hR hσ I.utility (fun S => rfl) I.property.2.1
  have hf' : ∀ k, (0:ℝ) ≤ ((I.val.senderUtility k : ℚ) : ℝ) := fun k => by
    exact_mod_cast I.property.2.1 k
  refine ⟨?_, fun _ _ _ _ => ENNReal.toReal_nonneg, fun j ξ a c b => ?_,
    fun j a c hc => r_start _ σ hR hσ j a c hc, fun j a c => r_finish _ σ hR hσ j a c,
    fun j ξ a c hj => r_out _ σ hR hσ j ξ a c hj, fun j ξ a c hj => r_skip _ σ hR hσ j ξ a c hj,
    fun j ξ a c hj => r_inn _ σ hR hσ j ξ a c hj,
    fun j ξ a c b hj hb => r_ovf _ σ hR hσ j ξ a c b hj hb,
    fun ξ b => r_law _ σ hR hσ ξ b, fun ξ b => r_mart _ σ hR hσ ξ b,
    fun a ha => r_rootGrid _ σ hR hσ a ha, r_prior1 _ σ hR hσ, r_prior0 _ σ hR hσ, hval⟩
  · rw [hval]
    exact Finset.sum_nonneg (fun a _ => mul_nonneg (hf' _) ENNReal.toReal_nonneg)
  · unfold Yf
    split_ifs
    · exact ENNReal.toReal_nonneg
    · exact le_rfl

end ForestPersuasion.SCAux

open ForestPersuasion.Symmetric ForestPersuasion.Compact in
theorem solution (I : Instance) {M : Type} (σ : Scheme I.val.n M)
    (hσ : GridSupported I.val.model σ) :
    ∃ W Y, CFeas I.val (value I.val.model I.utility σ) W Y :=
  ⟨_, _, ForestPersuasion.SCAux.main I σ hσ⟩
