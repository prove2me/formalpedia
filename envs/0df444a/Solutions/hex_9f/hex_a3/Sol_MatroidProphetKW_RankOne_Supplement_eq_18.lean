-- Prove2me | solution 1 for MatroidProphetKW.RankOne.Supplement.eq_18
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:19:47.449219+00:00
-- url     : https://prove2.me/submissions/c347df27-08fc-422b-9c92-3d9863bf585d

import Mathlib
import Definitions.hex_fb.hex_02.Def_MatroidProphetKW_Single_Setting
import Definitions.hex_75.hex_43.Def_MatroidProphetKW_Single_Algorithm
import Definitions.hex_91.hex_83.Def_MatroidProphetKW_Inter_Setting
import Definitions.hex_53.hex_75.Def_MatroidProphetKW_RankOne_Supplement_ValueDist
import Definitions.hex_04.hex_57.Def_MatroidProphetKW_RankOne_Supplement_Mechanisms

open MeasureTheory

open MatroidProphetKW
open MatroidProphetKW.RankOne
open MatroidProphetKW.RankOne.Supplement

/-- (18) (Kleinberg–Weinberg, arXiv:1201.4764v1, p. 14, proved on p. 15): in a BMUMD setting with
independent regular valuations, the expected revenue of mechanism `M`
(Algorithm 1) is at least that of `M^copies` (Algorithm 3, with the adversary of Algorithm 2):
`R(M) ≥ R(M^copies)`. First clause: a matroid constraint with the thresholds (9) of §3.3; second
clause: the intersection of `p ≥ 1` matroids with the thresholds of §4.2 at `α = 2p`. The
thresholds are computed from the laws of the clipped virtual values `max(φ_x(v_x), 0)`. -/
theorem solution {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ} (owner : α → Fin n)
    (D : α → ValueDist) (hreg : ∀ x, (D x).Regular) :
    (∀ M : Matroid α, M.E = Set.univ → IsUnitDemand (fun S => M.Indep (↑S : Set α)) owner →
      copiesRevenue D (fun S => M.Indep (↑S : Set α))
          (MatroidProphetKW.Single.kwT M (fun x => (D x).wLaw)) owner ≤
        (mechM D (fun S => M.Indep (↑S : Set α))
          (MatroidProphetKW.Single.kwT M (fun x => (D x).wLaw)) owner).revenue D) ∧
    (∀ (p : ℕ) (M : Fin p → Matroid α), 0 < p → (∀ j, (M j).E = Set.univ) →
      IsUnitDemand (MatroidProphetKW.Inter.IsIndep M) owner →
      copiesRevenue D (MatroidProphetKW.Inter.IsIndep M)
          (MatroidProphetKW.Inter.Tsum M (fun x => (D x).wLaw) (2 * p)) owner ≤
        (mechM D (MatroidProphetKW.Inter.IsIndep M)
          (MatroidProphetKW.Inter.Tsum M (fun x => (D x).wLaw) (2 * p)) owner).revenue D) := by
            classical
            have key : ∀ (feas : Finset α → Prop) (T : Finset α → α → ℝ),
                copiesRevenue D feas T owner ≤ (mechM D feas T owner).revenue D := by
              intro feas T
              let P := prior D
              have hPprob : IsProbabilityMeasure P := by
                unfold P prior; infer_instance
              let Vf := V D feas T owner
              let cM : ℕ → Finset α → (α → ℝ) → Option α := fun k A v =>
                if h : k < n then bidderChoice D feas T owner A ⟨k, h⟩ v else none
              let cC : ℕ → Finset α → (α → ℝ) → Option α := fun k A v =>
                if h : k < n then copiesChoice D feas T owner A ⟨k, h⟩ v else none
              let gain : ℕ → Finset α → Option α → ℝ := fun k A o =>
                match o with
                | some x => charge (price D feas T A x) + Vf (k+1) (insert x A)
                | none => Vf (k+1) A
              let mS : ℕ → (α → ℝ) → Finset α := fun k v => mStage D feas T owner v k
              let cS : ℕ → (α → ℝ) → Finset α := fun k v => copiesStage D feas T owner v k
              let pM : ℕ → (α → ℝ) → ℝ := fun k v =>
                match cM k (mS k v) v with
                | some x => charge (price D feas T (mS k v) x)
                | none => 0
              let pC : ℕ → (α → ℝ) → ℝ := fun k v =>
                match cC k (cS k v) v with
                | some x => charge (price D feas T (cS k v) x)
                | none => 0
              have hmS : ∀ k < n, ∀ v, mS (k+1) v = match cM k (mS k v) v with
                  | some x => insert x (mS k v) | none => mS k v := by
                intro k hk v
                simp only [mS, cM, dif_pos hk]
                rw [mStage, dif_pos hk]
                cases bidderChoice D feas T owner (mStage D feas T owner v k) ⟨k, hk⟩ v <;> rfl
              have hcS : ∀ k < n, ∀ v, cS (k+1) v = match cC k (cS k v) v with
                  | some x => insert x (cS k v) | none => cS k v := by
                intro k hk v
                simp only [cS, cC, dif_pos hk]
                rw [copiesStage, dif_pos hk]
                cases copiesChoice D feas T owner (copiesStage D feas T owner v k) ⟨k, hk⟩ v <;> rfl
              have hpMg : ∀ k < n, ∀ v, pM k v + Vf (k+1) (mS (k+1) v) = gain k (mS k v) (cM k (mS k v) v) := by
                intro k hk v
                rw [hmS k hk v]
                simp only [pM, gain]
                cases cM k (mS k v) v <;> simp
              have hpCg : ∀ k < n, ∀ v, pC k v + Vf (k+1) (cS (k+1) v) = gain k (cS k v) (cC k (cS k v) v) := by
                intro k hk v
                rw [hcS k hk v]
                simp only [pC, gain]
                cases cC k (cS k v) v <;> simp
              have hVn : ∀ A, Vf n A = 0 := by
                intro A; simp [Vf, V, Vaux]
              have hrevM : (mechM D feas T owner).revenue D = ∫ v, (∑ i ∈ Finset.range n, pM i v) + Vf n (mS n v) ∂P := by
                unfold BMech.revenue
                congr 1; funext v
                rw [hVn, add_zero, ← Fin.sum_univ_eq_sum_range (fun i => pM i v)]
                refine Finset.sum_congr rfl (fun i _ => ?_)
                simp only [pM, cM, mS, dif_pos i.isLt, Fin.eta]
                rfl
              have hrevC : copiesRevenue D feas T owner = ∫ v, (∑ i ∈ Finset.range n, pC i v) + Vf n (cS n v) ∂P := by
                unfold copiesRevenue
                congr 1; funext v
                rw [hVn, add_zero, ← Fin.sum_univ_eq_sum_range (fun i => pC i v)]
                unfold copiesPayment
                refine Finset.sum_congr rfl (fun i _ => ?_)
                simp only [pC, cC, cS, dif_pos i.isLt, Fin.eta]
                cases copiesChoice D feas T owner (copiesStage D feas T owner v ↑i) i v <;> rfl
              have hpoint : ∀ k < n, ∀ A v, gain k A (cC k A v) ≤ gain k A (cM k A v) := by
                have hpick : ∀ (S : Finset α) (x : α), pickFirst S = some x → x ∈ S := by
                  intro S x h
                  unfold pickFirst at h
                  split_ifs at h with hS
                  obtain ⟨y, hy, hyx⟩ := Finset.mem_image.1 (Finset.min'_mem _ (hS.image (Fintype.equivFin α)))
                  rw [← hyx] at h
                  simp only [Equiv.symm_apply_apply, Option.some.injEq] at h
                  rw [← h]; exact hy
                have hpickN : ∀ (S : Finset α), pickFirst S = none → S = ∅ := by
                  intro S h
                  unfold pickFirst at h
                  split_ifs at h with hS
                  exact Finset.not_nonempty_iff_eq_empty.1 hS
                have hsortPW : ∀ (i : Fin n) (key : α → WithTop ℝ), (sortGroup owner i key).Pairwise
                    (fun x y => key x < key y ∨ (key x = key y ∧ Fintype.equivFin α x ≤ Fintype.equivFin α y)) := by
                  intro i key
                  haveI : Std.Total (fun x y : α => key x < key y ∨ (key x = key y ∧ Fintype.equivFin α x ≤ Fintype.equivFin α y)) :=
                    ⟨fun x y => by
                      rcases lt_trichotomy (key x) (key y) with h | h | h
                      · exact Or.inl (Or.inl h)
                      · rcases le_total (Fintype.equivFin α x) (Fintype.equivFin α y) with h' | h'
                        · exact Or.inl (Or.inr ⟨h, h'⟩)
                        · exact Or.inr (Or.inr ⟨h.symm, h'⟩)
                      · exact Or.inr (Or.inl h)⟩
                  haveI : IsTrans α (fun x y : α => key x < key y ∨ (key x = key y ∧ Fintype.equivFin α x ≤ Fintype.equivFin α y)) :=
                    ⟨fun x y z hxy hyz => by
                      rcases hxy with h1 | ⟨h1, h1'⟩ <;> rcases hyz with h2 | ⟨h2, h2'⟩
                      · exact Or.inl (h1.trans h2)
                      · exact Or.inl (h2 ▸ h1)
                      · exact Or.inl (h1 ▸ h2)
                      · exact Or.inr ⟨h1.trans h2, h1'.trans h2'⟩⟩
                  exact List.pairwise_insertionSort _ _
                have hfind : ∀ (l : List α) (r : α → α → Prop) (p : α → Bool) (y : α), l.Pairwise r →
                    l.find? p = some y → p y ∧ y ∈ l ∧ ∀ z ∈ l, p z → z = y ∨ r y z := by
                  intro l r p y
                  induction l with
                  | nil => intro _ h; simp at h
                  | cons a t ih =>
                    intro hpw h
                    rw [List.pairwise_cons] at hpw
                    rw [List.find?_cons] at h
                    cases hpa : p a
                    · rw [hpa] at h
                      obtain ⟨h1, h2, h3⟩ := ih hpw.2 h
                      refine ⟨h1, List.mem_cons_of_mem _ h2, fun z hz hpz => ?_⟩
                      rcases List.mem_cons.1 hz with rfl | hz
                      · rw [hpa] at hpz; exact absurd hpz (by simp)
                      · exact h3 z hz hpz
                    · rw [hpa] at h
                      simp only [Option.some.injEq] at h
                      subst h
                      refine ⟨hpa, List.mem_cons_self, fun z hz hpz => ?_⟩
                      rcases List.mem_cons.1 hz with rfl | hz
                      · exact Or.inl rfl
                      · exact Or.inr (hpw.1 z hz)
                intro k hk A v
                simp only [cC, cM, dif_pos hk]
                set i : Fin n := ⟨k, hk⟩
                set key : α → WithTop ℝ := fun x => price D feas T A x + ((Vf (k+1) (insert x A) : ℝ) : WithTop ℝ) with hkey
                have hord : advGroupOrder D feas T owner A i = sortGroup owner i key := rfl
                have hPW := hsortPW i key
                have hmem : ∀ z, z ∈ sortGroup owner i key ↔ owner z = i := by
                  intro z; unfold sortGroup; rw [List.mem_insertionSort]; simp
                have hcM_some : ∀ x, bidderChoice D feas T owner A i v = some x → owner x = i ∧ price D feas T A x ≤ ((v x : ℝ) : WithTop ℝ) := by
                  intro x hx
                  unfold bidderChoice at hx
                  have := hpick _ _ hx
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
                  exact this.1
                have hcM_none : bidderChoice D feas T owner A i v = none → ∀ x, owner x = i → ¬ price D feas T A x ≤ ((v x : ℝ) : WithTop ℝ) := by
                  intro hx x hxi hxp
                  unfold bidderChoice at hx
                  have h0 := hpickN _ hx
                  set K := Finset.univ.filter (fun x => owner x = i ∧ price D feas T A x ≤ ((v x : ℝ) : WithTop ℝ)) with hK
                  have hKne : K.Nonempty := ⟨x, by simp [K, hxi, hxp]⟩
                  obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image K (fun y => v y - charge (price D feas T A y)) hKne
                  have : m ∈ K.filter (fun x => ∀ y ∈ K, v y - charge (price D feas T A y) ≤ v x - charge (price D feas T A x)) := Finset.mem_filter.2 ⟨hm, hmax⟩
                  rw [h0] at this; simp at this
                have hcC_some : ∀ y, copiesChoice D feas T owner A i v = some y → (owner y = i ∧ price D feas T A y ≤ ((v y : ℝ) : WithTop ℝ)) ∧ ∀ z, owner z = i → price D feas T A z ≤ ((v z : ℝ) : WithTop ℝ) → key y ≤ key z := by
                  intro y hy
                  unfold copiesChoice at hy
                  rw [hord] at hy
                  obtain ⟨hpy, hyl, hz⟩ := hfind _ _ _ _ hPW hy
                  refine ⟨⟨(hmem y).1 hyl, by simpa using hpy⟩, fun z hzi hzp => ?_⟩
                  rcases hz z ((hmem z).2 hzi) (by simpa using hzp) with h | h
                  · rw [h]
                  · rcases h with h | h
                    · exact h.le
                    · exact h.1.le
                have hcC_none : copiesChoice D feas T owner A i v = none → ∀ x, owner x = i → ¬ price D feas T A x ≤ ((v x : ℝ) : WithTop ℝ) := by
                  intro hy x hxi hxp
                  unfold copiesChoice at hy
                  rw [hord, List.find?_eq_none] at hy
                  exact hy x ((hmem x).2 hxi) (by simpa using hxp)
                rcases hM : bidderChoice D feas T owner A i v with _ | x <;>
                  rcases hCc : copiesChoice D feas T owner A i v with _ | y
                · exact le_rfl
                · exfalso
                  obtain ⟨⟨h1, h2⟩, _⟩ := hcC_some y hCc
                  exact hcM_none hM y h1 h2
                · exfalso
                  obtain ⟨h1, h2⟩ := hcM_some x hM
                  exact hcC_none hCc x h1 h2
                · obtain ⟨h1, h2⟩ := hcM_some x hM
                  obtain ⟨⟨_, hy2⟩, hyz⟩ := hcC_some y hCc
                  have hk := hyz x h1 h2
                  simp only [gain]
                  obtain ⟨px, hpx⟩ : ∃ r : ℝ, price D feas T A x = r :=
                    ⟨(price D feas T A x).untop (ne_top_of_le_ne_top WithTop.coe_ne_top h2), by simp⟩
                  obtain ⟨py, hpy⟩ : ∃ r : ℝ, price D feas T A y = r :=
                    ⟨(price D feas T A y).untop (ne_top_of_le_ne_top WithTop.coe_ne_top hy2), by simp⟩
                  simp only [key, hpx, hpy] at hk
                  rw [hpx, hpy]
                  simp only [charge, WithTop.untopD_coe]
                  exact_mod_cast hk
              -- encoding of all comparisons
              let e : (α → ℝ) → (Finset α → α → Bool) × (Finset α → α → α → Bool) := fun v =>
                (fun A x => decide (price D feas T A x ≤ ((v x : ℝ) : WithTop ℝ)),
                 fun A x y => decide (v y - charge (price D feas T A y) ≤ v x - charge (price D feas T A x)))
              have he_meas : Measurable e := by
                refine Measurable.prodMk ?_ ?_
                · refine measurable_pi_lambda _ (fun A => measurable_pi_lambda _ (fun x => ?_))
                  refine measurable_to_bool ?_
                  by_cases hp : price D feas T A x = ⊤
                  · have : (fun v : α → ℝ => decide (price D feas T A x ≤ ((v x : ℝ) : WithTop ℝ))) ⁻¹' {true} = ∅ := by
                      ext v; simp [hp]
                    rw [this]; exact MeasurableSet.empty
                  · obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 hp
                    have : (fun v : α → ℝ => decide (price D feas T A x ≤ ((v x : ℝ) : WithTop ℝ))) ⁻¹' {true} = {v | r ≤ v x} := by
                      ext v; simp [← hr]
                    rw [this]; exact measurableSet_le measurable_const (measurable_pi_apply x)
                · refine measurable_pi_lambda _ (fun A => measurable_pi_lambda _ (fun x => measurable_pi_lambda _ (fun y => ?_)))
                  refine measurable_to_bool ?_
                  have : (fun v : α → ℝ => decide (v y - charge (price D feas T A y) ≤ v x - charge (price D feas T A x))) ⁻¹' {true} = {v | v y - charge (price D feas T A y) ≤ v x - charge (price D feas T A x)} := by
                    ext v; simp
                  rw [this]
                  exact measurableSet_le ((measurable_pi_apply y).sub measurable_const) ((measurable_pi_apply x).sub measurable_const)
              have hfacM : ∀ Ψ : (α → ℝ) → ℝ, (∀ v w, e v = e w → Ψ v = Ψ w) → Measurable Ψ := by
                intro Ψ hΨ
                have : Ψ = (fun c => Ψ (Function.invFun e c)) ∘ e := by
                  funext v; exact hΨ _ _ (Function.invFun_eq (⟨v, rfl⟩ : ∃ w, e w = e v)).symm
                rw [this]; exact (measurable_of_finite _).comp he_meas
              have hfacI : ∀ Ψ : (α → ℝ) → ℝ, (∀ v w, e v = e w → Ψ v = Ψ w) → Integrable Ψ P := by
                intro Ψ hΨ
                refine Integrable.of_bound (hfacM Ψ hΨ).aestronglyMeasurable (∑ c, |Ψ (Function.invFun e c)|)
                  (Filter.Eventually.of_forall fun v => ?_)
                rw [Real.norm_eq_abs, hΨ v _ (Function.invFun_eq (⟨v, rfl⟩ : ∃ w, e w = e v)).symm]
                exact Finset.single_le_sum (f := fun c => |Ψ (Function.invFun e c)|) (fun c _ => abs_nonneg _) (Finset.mem_univ (e v))
              have he_iff : ∀ v w, e v = e w →
                  (∀ A x, price D feas T A x ≤ ((v x : ℝ) : WithTop ℝ) ↔ price D feas T A x ≤ ((w x : ℝ) : WithTop ℝ)) ∧
                  (∀ A x y, v y - charge (price D feas T A y) ≤ v x - charge (price D feas T A x) ↔
                    w y - charge (price D feas T A y) ≤ w x - charge (price D feas T A x)) := by
                intro v w h
                simp only [e, Prod.mk.injEq] at h
                refine ⟨fun A x => ?_, fun A x y => ?_⟩
                · have := congrFun (congrFun h.1 A) x; simpa using this
                · have := congrFun (congrFun (congrFun h.2 A) x) y; simpa using this
              have hcongB : ∀ v w, e v = e w → ∀ A i, bidderChoice D feas T owner A i v = bidderChoice D feas T owner A i w := by
                intro v w h A i
                obtain ⟨h1, h2⟩ := he_iff v w h
                simp only [bidderChoice, h1, h2]
              have hcongC : ∀ v w, e v = e w → ∀ A i, copiesChoice D feas T owner A i v = copiesChoice D feas T owner A i w := by
                intro v w h A i
                obtain ⟨h1, h2⟩ := he_iff v w h
                simp only [copiesChoice, h1]
              have hcongcM : ∀ v w, e v = e w → ∀ k A, cM k A v = cM k A w := by
                intro v w h k A; simp only [cM]; split_ifs <;> simp [hcongB v w h]
              have hcongcC : ∀ v w, e v = e w → ∀ k A, cC k A v = cC k A w := by
                intro v w h k A; simp only [cC]; split_ifs <;> simp [hcongC v w h]
              have hcongmS : ∀ v w, e v = e w → ∀ k, mS k v = mS k w := by
                intro v w h k
                induction k with
                | zero => rfl
                | succ k ih =>
                  by_cases hk : k < n
                  · rw [hmS k hk, hmS k hk, ih, hcongcM v w h]
                  · show mStage D feas T owner v (k+1) = mStage D feas T owner w (k+1)
                    rw [mStage, dif_neg hk, mStage, dif_neg hk]; exact ih
              have hcongcS : ∀ v w, e v = e w → ∀ k, cS k v = cS k w := by
                intro v w h k
                induction k with
                | zero => rfl
                | succ k ih =>
                  by_cases hk : k < n
                  · rw [hcS k hk, hcS k hk, ih, hcongcC v w h]
                  · show copiesStage D feas T owner v (k+1) = copiesStage D feas T owner w (k+1)
                    rw [copiesStage, dif_neg hk, copiesStage, dif_neg hk]; exact ih
              -- coordinate dependence
              have hfindcongr : ∀ (l : List α) (p q : α → Bool), (∀ x ∈ l, p x = q x) → l.find? p = l.find? q := by
                intro l p q h
                induction l with
                | nil => rfl
                | cons a t ih =>
                  rw [List.find?_cons, List.find?_cons, h a List.mem_cons_self,
                    ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]
              have hmemSG : ∀ (i : Fin n) (key : α → WithTop ℝ) z, z ∈ sortGroup owner i key ↔ owner z = i := by
                intro i key z; unfold sortGroup; rw [List.mem_insertionSort]; simp
              have hdepB : ∀ v w (i : Fin n), (∀ x, owner x = i → v x = w x) → ∀ A,
                  bidderChoice D feas T owner A i v = bidderChoice D feas T owner A i w := by
                intro v w i hvw A
                have hK : Finset.univ.filter (fun x => owner x = i ∧ price D feas T A x ≤ ((v x : ℝ) : WithTop ℝ)) =
                    Finset.univ.filter (fun x => owner x = i ∧ price D feas T A x ≤ ((w x : ℝ) : WithTop ℝ)) :=
                  Finset.filter_congr (fun x _ => by
                    constructor <;> rintro ⟨h1, h2⟩
                    · exact ⟨h1, by rwa [hvw x h1] at h2⟩
                    · exact ⟨h1, by rwa [hvw x h1]⟩)
                simp only [bidderChoice]
                rw [hK]
                congr 1
                apply Finset.filter_congr
                intro x hx
                have hxi : owner x = i := (Finset.mem_filter.1 hx).2.1
                rw [hvw x hxi]
                refine forall₂_congr (fun y hy => ?_)
                rw [hvw y (Finset.mem_filter.1 hy).2.1]
              have hdepC : ∀ v w (i : Fin n), (∀ x, owner x = i → v x = w x) → ∀ A,
                  copiesChoice D feas T owner A i v = copiesChoice D feas T owner A i w := by
                intro v w i hvw A
                unfold copiesChoice advGroupOrder
                apply hfindcongr
                intro x hx
                rw [hvw x ((hmemSG _ _ x).1 hx)]
              have hdepmS : ∀ k v w, (∀ x, (owner x : ℕ) < k → v x = w x) → mS k v = mS k w := by
                intro k
                induction k with
                | zero => intro v w _; rfl
                | succ k ih =>
                  intro v w hvw
                  have ih' := ih v w (fun x hx => hvw x (Nat.lt_succ_of_lt hx))
                  by_cases hk : k < n
                  · rw [hmS k hk, hmS k hk, ih']
                    simp only [cM, dif_pos hk]
                    rw [hdepB v w ⟨k, hk⟩ (fun x hx => hvw x (by rw [hx]; exact Nat.lt_succ_self k))]
                  · show mStage D feas T owner v (k+1) = mStage D feas T owner w (k+1)
                    rw [mStage, dif_neg hk, mStage, dif_neg hk]; exact ih'
              have hdepcS : ∀ k v w, (∀ x, (owner x : ℕ) < k → v x = w x) → cS k v = cS k w := by
                intro k
                induction k with
                | zero => intro v w _; rfl
                | succ k ih =>
                  intro v w hvw
                  have ih' := ih v w (fun x hx => hvw x (Nat.lt_succ_of_lt hx))
                  by_cases hk : k < n
                  · rw [hcS k hk, hcS k hk, ih']
                    simp only [cC, dif_pos hk]
                    rw [hdepC v w ⟨k, hk⟩ (fun x hx => hvw x (by rw [hx]; exact Nat.lt_succ_self k))]
                  · show copiesStage D feas T owner v (k+1) = copiesStage D feas T owner w (k+1)
                    rw [copiesStage, dif_neg hk, copiesStage, dif_neg hk]; exact ih'
              -- independence
              have hind : ∀ (S U : Finset α), Disjoint S U → ∀ f g : (α → ℝ) → ℝ, Measurable f → Measurable g →
                  (∀ v w, (∀ x ∈ S, v x = w x) → f v = f w) → (∀ v w, (∀ x ∈ U, v x = w x) → g v = g w) →
                  ∫ v, f v * g v ∂P = (∫ v, f v ∂P) * (∫ v, g v ∂P) := by
                intro S U hSU f g hf hg hfS hgU
                have hI : ProbabilityTheory.iIndepFun (fun x (v : α → ℝ) => v x) P :=
                  ProbabilityTheory.iIndepFun_pi (μ := fun x => (D x).law) (X := fun x (r : ℝ) => r)
                    (fun x => aemeasurable_id)
                have hI2 := hI.indepFun_finset S U hSU (fun x => measurable_pi_apply x)
                let extS : (S → ℝ) → (α → ℝ) := fun u x => if h : x ∈ S then u ⟨x, h⟩ else 0
                let extU : (U → ℝ) → (α → ℝ) := fun u x => if h : x ∈ U then u ⟨x, h⟩ else 0
                have hextS : Measurable extS := by
                  refine measurable_pi_lambda _ (fun x => ?_)
                  by_cases h : x ∈ S
                  · simp only [extS, dif_pos h]; exact measurable_pi_apply _
                  · simp only [extS, dif_neg h]; exact measurable_const
                have hextU : Measurable extU := by
                  refine measurable_pi_lambda _ (fun x => ?_)
                  by_cases h : x ∈ U
                  · simp only [extU, dif_pos h]; exact measurable_pi_apply _
                  · simp only [extU, dif_neg h]; exact measurable_const
                have hf' : f = (f ∘ extS) ∘ (fun v (x : S) => v x) := by
                  funext v; apply hfS; intro x hx; simp [extS, hx]
                have hg' : g = (g ∘ extU) ∘ (fun v (x : U) => v x) := by
                  funext v; apply hgU; intro x hx; simp [extU, hx]
                have hfg : ProbabilityTheory.IndepFun f g P := by
                  rw [hf', hg']; exact hI2.comp (hf.comp hextS) (hg.comp hextU)
                exact hfg.integral_mul_eq_mul_integral hf.aestronglyMeasurable hg.aestronglyMeasurable
              have hF4 : ∀ k < n, ∀ A, ∫ v, gain k A (cC k A v) ∂P = Vf k A := by
                intro k hk A
                have hq : ∀ a : α, ∫ v, (if price D feas T A a ≤ ((v a : ℝ) : WithTop ℝ) then (1:ℝ) else 0) ∂P
                    = 1 - cdfTop (D a) (price D feas T A a) := by
                  intro a
                  by_cases hp : price D feas T A a = ⊤
                  · simp [hp, cdfTop]
                  · obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 hp
                    rw [← hr]
                    have hset : (fun v : α → ℝ => if ((r : WithTop ℝ) ≤ ((v a : ℝ) : WithTop ℝ)) then (1:ℝ) else 0) =
                        Set.indicator ((fun v : α → ℝ => v a) ⁻¹' Set.Ici r) 1 := by
                      funext v; simp [Set.indicator]
                    rw [hset, integral_indicator_one ((measurable_pi_apply a) measurableSet_Ici)]
                    have hmp := measurePreserving_eval (fun x => (D x).law) a
                    simp only [P, prior]
                    rw [measureReal_def, hmp.measure_preimage measurableSet_Ici.nullMeasurableSet, ← measureReal_def]
                    haveI : NullSingletonClass (D a).law := ⟨fun r => by
                      unfold ValueDist.law
                      rw [withDensity_apply _ (measurableSet_singleton r)]
                      apply setLIntegral_measure_zero
                      rw [Measure.restrict_apply (measurableSet_singleton r)]
                      exact measure_mono_null Set.inter_subset_left Real.volume_singleton⟩
                    simp only [cdfTop, ValueDist.cdf]
                    rw [← Set.compl_Iio, measureReal_compl measurableSet_Iio, probReal_univ,
                      measureReal_congr Iio_ae_eq_Iic]
                have hgen : ∀ (l : List α), l.Nodup → ∀ (h : α → ℝ) (h0 : ℝ),
                    ∫ v, (match l.find? (fun x => decide (price D feas T A x ≤ ((v x : ℝ) : WithTop ℝ))) with
                      | some x => h x | none => h0) ∂P =
                    (∏ j : Fin l.length, cdfTop (D l[j]) (price D feas T A l[j])) * h0 +
                      ∑ i : Fin l.length, (∏ j ∈ Finset.univ.filter (fun j => j < i),
                        cdfTop (D l[j]) (price D feas T A l[j])) *
                        (1 - cdfTop (D l[i]) (price D feas T A l[i])) * h l[i] := by
                  intro l
                  induction l with
                  | nil => intro _ h h0; simp
                  | cons a t ih =>
                    intro hnd h h0
                    rw [List.nodup_cons] at hnd
                    set G : (α → ℝ) → ℝ := fun v => match t.find? (fun x => decide (price D feas T A x ≤ ((v x : ℝ) : WithTop ℝ))) with
                      | some x => h x | none => h0 with hG
                    set Ia : (α → ℝ) → ℝ := fun v => if price D feas T A a ≤ ((v a : ℝ) : WithTop ℝ) then (1:ℝ) else 0 with hIa
                    have hpt : ∀ v, (match (a :: t).find? (fun x => decide (price D feas T A x ≤ ((v x : ℝ) : WithTop ℝ))) with
                        | some x => h x | none => h0) = Ia v * h a + G v - Ia v * G v := by
                      intro v
                      rw [List.find?_cons]
                      by_cases hpa : price D feas T A a ≤ ((v a : ℝ) : WithTop ℝ)
                      · simp [hpa, Ia]
                      · simp [hpa, Ia, G]
                    simp_rw [hpt]
                    have hGe : ∀ v w, e v = e w → G v = G w := by
                      intro v w hvw
                      simp only [G]
                      rw [hfindcongr t _ (fun x => decide (price D feas T A x ≤ ((w x : ℝ) : WithTop ℝ)))
                        (fun x _ => by simp [(he_iff v w hvw).1 A x])]
                    have hIe : ∀ v w, e v = e w → Ia v = Ia w := by
                      intro v w hvw; simp only [Ia, (he_iff v w hvw).1 A a]
                    have hGI := hfacI G hGe
                    have hII := hfacI Ia hIe
                    have hIGI : Integrable (fun v => Ia v * G v) P := hfacI _ (fun v w h => by rw [hIe v w h, hGe v w h])
                    have hsumI : Integrable (fun v => Ia v * h a + G v) P := (hII.mul_const _).add hGI
                    rw [integral_sub hsumI hIGI, integral_add (hII.mul_const _) hGI,
                      integral_mul_const, ih hnd.2 h h0,
                      hind {a} t.toFinset (by simpa using hnd.1) Ia G (hfacM Ia hIe) (hfacM G hGe)
                        (fun v w hvw => by simp only [Ia, hvw a (Finset.mem_singleton_self a)])
                        (fun v w hvw => by
                          simp only [G]
                          rw [hfindcongr t _ (fun x => decide (price D feas T A x ≤ ((w x : ℝ) : WithTop ℝ)))
                            (fun x hx => by rw [hvw x (List.mem_toFinset.2 hx)])]),
                      ih hnd.2 h h0, hq a]
                    simp [Fin.prod_univ_succ, Fin.sum_univ_succ, Finset.prod_filter, Fin.succ_lt_succ_iff, Fin.succ_pos]
                    simp only [mul_assoc]
                    rw [← Finset.mul_sum]
                    ring
                have hVk : Vf k A = Vstep D feas T owner ⟨k, hk⟩ (Vf (k+1)) A := by
                  have h1 : n - k = (n - (k+1)) + 1 := by omega
                  simp only [Vf, V]
                  rw [h1, Vaux, dif_pos hk]
                  rfl
                have hnd : (advGroupOrder D feas T owner A ⟨k, hk⟩).Nodup := by
                  unfold advGroupOrder sortGroup
                  exact (List.perm_insertionSort _ _).nodup_iff.2 (Finset.nodup_toList _)
                have hpt : ∀ v, gain k A (cC k A v) =
                    match (advGroupOrder D feas T owner A ⟨k, hk⟩).find?
                      (fun x => decide (price D feas T A x ≤ ((v x : ℝ) : WithTop ℝ))) with
                    | some x => charge (price D feas T A x) + Vf (k+1) (insert x A) | none => Vf (k+1) A := by
                  intro v
                  simp only [cC, dif_pos hk, copiesChoice]
                  cases (advGroupOrder D feas T owner A ⟨k, hk⟩).find?
                    (fun x => decide (price D feas T A x ≤ ((v x : ℝ) : WithTop ℝ))) <;> rfl
                simp_rw [hpt]
                rw [hgen _ hnd, hVk]
                rfl
              have hF5 : ∀ k < n, ∀ Af : (α → ℝ) → Finset α, (∀ v w, e v = e w → Af v = Af w) →
                  (∀ v w, (∀ x, (owner x : ℕ) < k → v x = w x) → Af v = Af w) →
                  ∫ v, gain k (Af v) (cC k (Af v) v) ∂P = ∫ v, Vf k (Af v) ∂P := by
                intro k hk Af hAe hAd
                have h1 : ∀ v, gain k (Af v) (cC k (Af v) v) = ∑ A, (if Af v = A then (1:ℝ) else 0) * gain k A (cC k A v) := by
                  intro v; simp
                have h2 : ∀ v, Vf k (Af v) = ∑ A, (if Af v = A then (1:ℝ) else 0) * Vf k A := by
                  intro v; simp
                simp_rw [h1, h2]
                have hindI : ∀ A, Integrable (fun v => if Af v = A then (1:ℝ) else 0) P := fun A =>
                  hfacI _ (fun v w h => by simp only [hAe v w h])
                have hgI : ∀ A, (∀ v w, e v = e w → gain k A (cC k A v) = gain k A (cC k A w)) := fun A v w h => by
                  rw [hcongcC v w h]
                rw [integral_finsetSum _ (fun A _ => hfacI _ (fun v w h => by simp only [hAe v w h, hgI A v w h])),
                  integral_finsetSum _ (fun A _ => (hindI A).mul_const _)]
                refine Finset.sum_congr rfl (fun A _ => ?_)
                rw [hind (Finset.univ.filter (fun x => (owner x : ℕ) < k)) (Finset.univ.filter (fun x => (owner x : ℕ) = k))
                  (Finset.disjoint_filter.2 (fun x _ h1 h2 => by omega)) _ _
                  (hfacM _ (fun v w h => by simp only [hAe v w h])) (hfacM _ (hgI A))
                  (fun v w hvw => by rw [hAd v w (fun x hx => hvw x (by simpa using hx))])
                  (fun v w hvw => by
                    simp only [cC, dif_pos hk]
                    rw [hdepC v w ⟨k, hk⟩ (fun x hx => hvw x (by simp only [Finset.mem_filter, Finset.mem_univ, true_and, hx]))]),
                  integral_mul_const, hF4 k hk A]
              have hpCe : ∀ v w, e v = e w → ∀ i, pC i v = pC i w := by
                intro v w h i; simp only [pC]; rw [hcongcS v w h i, hcongcC v w h]
              have hpMe : ∀ v w, e v = e w → ∀ i, pM i v = pM i w := by
                intro v w h i; simp only [pM]; rw [hcongmS v w h i, hcongcM v w h]
              have hsumCI : ∀ k, Integrable (fun v => ∑ i ∈ Finset.range k, pC i v) P := fun k =>
                hfacI _ (fun v w h => Finset.sum_congr rfl (fun i _ => hpCe v w h i))
              have hsumMI : ∀ k, Integrable (fun v => ∑ i ∈ Finset.range k, pM i v) P := fun k =>
                hfacI _ (fun v w h => Finset.sum_congr rfl (fun i _ => hpMe v w h i))
              have hM : ∀ k ≤ n, Vf 0 ∅ ≤ ∫ v, (∑ i ∈ Finset.range k, pM i v) + Vf k (mS k v) ∂P := by
                intro k hk
                induction k with
                | zero => simp [mS, mStage]
                | succ k ih =>
                  have hk' : k < n := hk
                  refine (ih hk'.le).trans ?_
                  have : ∀ v, (∑ i ∈ Finset.range (k+1), pM i v) + Vf (k+1) (mS (k+1) v) =
                      (∑ i ∈ Finset.range k, pM i v) + gain k (mS k v) (cM k (mS k v) v) := by
                    intro v; rw [Finset.sum_range_succ, add_assoc, hpMg k hk' v]
                  simp_rw [this]
                  have hVI : Integrable (fun v => Vf k (mS k v)) P := hfacI _ (fun v w h => by rw [hcongmS v w h])
                  have hgCI : Integrable (fun v => gain k (mS k v) (cC k (mS k v) v)) P :=
                    hfacI _ (fun v w h => by rw [hcongmS v w h, hcongcC v w h])
                  have hgMI : Integrable (fun v => gain k (mS k v) (cM k (mS k v) v)) P :=
                    hfacI _ (fun v w h => by rw [hcongmS v w h, hcongcM v w h])
                  rw [integral_add (hsumMI k) hVI, integral_add (hsumMI k) hgMI,
                    ← hF5 k hk' (mS k) (fun v w h => hcongmS v w h k) (fun v w h => hdepmS k v w h)]
                  exact add_le_add_right (integral_mono hgCI hgMI (fun v => hpoint k hk' _ v)) _
              have hC : ∀ k ≤ n, ∫ v, (∑ i ∈ Finset.range k, pC i v) + Vf k (cS k v) ∂P = Vf 0 ∅ := by
                intro k hk
                induction k with
                | zero => simp [cS, copiesStage]
                | succ k ih =>
                  have hk' : k < n := hk
                  rw [← ih hk'.le]
                  have : ∀ v, (∑ i ∈ Finset.range (k+1), pC i v) + Vf (k+1) (cS (k+1) v) =
                      (∑ i ∈ Finset.range k, pC i v) + gain k (cS k v) (cC k (cS k v) v) := by
                    intro v; rw [Finset.sum_range_succ, add_assoc, hpCg k hk' v]
                  simp_rw [this]
                  have hVI : Integrable (fun v => Vf k (cS k v)) P := hfacI _ (fun v w h => by rw [hcongcS v w h])
                  have hgCI : Integrable (fun v => gain k (cS k v) (cC k (cS k v) v)) P :=
                    hfacI _ (fun v w h => by rw [hcongcS v w h, hcongcC v w h])
                  rw [integral_add (hsumCI k) hVI, integral_add (hsumCI k) hgCI,
                    hF5 k hk' (cS k) (fun v w h => hcongcS v w h k) (fun v w h => hdepcS k v w h)]
              rw [hrevM, hrevC, hC n le_rfl]
              exact hM n le_rfl
            exact ⟨fun M _ _ => key _ _, fun p M _ _ _ => key _ _⟩
