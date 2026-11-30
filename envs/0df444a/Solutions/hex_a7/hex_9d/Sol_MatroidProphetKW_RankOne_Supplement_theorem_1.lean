-- Prove2me | solution 1 for MatroidProphetKW.RankOne.Supplement.theorem_1
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:51:48.172595+00:00
-- url     : https://prove2.me/submissions/52f376cb-a98a-4e6a-8fdc-f2cc2f99f340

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
set_option maxHeartbeats 0

/-- Corrected Theorem 1 (Kleinberg–Weinberg, arXiv:1201.4764v1, p. 14): for BMUMD settings with independent
regular valuations with vanishing upper revenue tail, mechanism `M` (Algorithm 1) is an individually rational,
truthful deterministic mechanism whose expected revenue is at least `1/2` (matroid feasibility
constraint, thresholds (9) of §3.3) resp. `1/(4p − 2)` (intersection of `p ≥ 1` matroids,
thresholds of §4.2 at `α = 2p`) of the expected revenue of every individually rational and
truthful deterministic mechanism for the instance.
The upper-tail premise is an explicit repair: §6 omits the boundary condition
`v * Pr[value > v] → 0`, and the printed claim fails for an equal-revenue tail
(see the supplement DISPROOF.md). Finite means imply this condition; they are not required.
Both approximation factors and both feasibility classes are retained, on possibly unbounded supports. -/
theorem solution {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ} (owner : α → Fin n)
    (D : α → ValueDist) (hreg : ∀ x, (D x).Regular)
    (htail : ∀ x, Filter.Tendsto (fun v : ℝ => v * (D x).law.real (Set.Ioi v))
      Filter.atTop (nhds 0)) :
    (∀ M : Matroid α, M.E = Set.univ → IsUnitDemand (fun S => M.Indep (↑S : Set α)) owner →
      IsTruthfulIR D (fun S => M.Indep (↑S : Set α)) owner
          (mechM D (fun S => M.Indep (↑S : Set α))
            (MatroidProphetKW.Single.kwT M (fun x => (D x).wLaw)) owner) ∧
      ∀ A : BMech α n, IsTruthfulIR D (fun S => M.Indep (↑S : Set α)) owner A →
        A.revenue D ≤ 2 * (mechM D (fun S => M.Indep (↑S : Set α))
          (MatroidProphetKW.Single.kwT M (fun x => (D x).wLaw)) owner).revenue D) ∧
    (∀ (p : ℕ) (M : Fin p → Matroid α), 0 < p → (∀ j, (M j).E = Set.univ) →
      IsUnitDemand (MatroidProphetKW.Inter.IsIndep M) owner →
      IsTruthfulIR D (MatroidProphetKW.Inter.IsIndep M) owner
          (mechM D (MatroidProphetKW.Inter.IsIndep M)
            (MatroidProphetKW.Inter.Tsum M (fun x => (D x).wLaw) (2 * p)) owner) ∧
      ∀ A : BMech α n, IsTruthfulIR D (MatroidProphetKW.Inter.IsIndep M) owner A →
        A.revenue D ≤ (4 * (p : ℝ) - 2) * (mechM D (MatroidProphetKW.Inter.IsIndep M)
          (MatroidProphetKW.Inter.Tsum M (fun x => (D x).wLaw) (2 * p)) owner).revenue D) := by
            classical
            have hpick_mem : ∀ (S : Finset α) (x : α), pickFirst S = some x → x ∈ S := by
              intro S x hx
              unfold pickFirst at hx
              split_ifs at hx with h
              · have he := Option.some.inj hx
                have hm := Finset.min'_mem (S.image (Fintype.equivFin α)) (h.image _)
                obtain ⟨y, hy, heq⟩ := Finset.mem_image.mp hm
                have hxy : y = x := by
                  simpa only [← heq, Equiv.symm_apply_apply] using he
                simpa [hxy] using hy
            have hpick_none : ∀ (S : Finset α), pickFirst S = none ↔ S = ∅ := by
              intro S
              unfold pickFirst
              split_ifs with h
              · simp [h.ne_empty]
              · simp_all only [Finset.not_nonempty_iff_eq_empty]
            have hchoice : ∀ (feas : Finset α → Prop) (T : Finset α → α → ℝ)
                (A : Finset α) (i : Fin n) (b : α → ℝ) (x : α),
                bidderChoice D feas T owner A i b = some x →
                owner x = i ∧ price D feas T A x ≤ (b x : WithTop ℝ) ∧
                ∀ y, owner y = i → price D feas T A y ≤ (b y : WithTop ℝ) →
                  b y - charge (price D feas T A y) ≤ b x - charge (price D feas T A x) := by
              intro feas T A i b x hx
              have hm := hpick_mem _ x hx
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
              exact ⟨hm.1.1, hm.1.2, fun y hy hp => hm.2 y (by simp [hy, hp])⟩
            have hprice : ∀ (feas : Finset α → Prop) (T : Finset α → α → ℝ)
                (A : Finset α) (x : α) (v : ℝ), price D feas T A x ≤ (v : WithTop ℝ) →
                feas (insert x A) ∧ charge (price D feas T A x) ≤ v := by
              intro feas T A x v hv
              have hfin : price D feas T A x ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top hv
              have hf : feas (insert x A) := by
                by_contra hn
                simp [price, hn] at hfin
              refine ⟨hf, ?_⟩
              obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp hfin
              rw [← hr] at hv ⊢
              simpa [charge] using hv
            have hchoice_none : ∀ (feas : Finset α → Prop) (T : Finset α → α → ℝ)
                (A : Finset α) (i : Fin n) (b : α → ℝ),
                bidderChoice D feas T owner A i b = none →
                ∀ x, owner x = i → ¬ price D feas T A x ≤ (b x : WithTop ℝ) := by
              intro feas T A i b hn x hx hp
              let K := Finset.univ.filter (fun y => owner y = i ∧
                price D feas T A y ≤ (b y : WithTop ℝ))
              have hxK : x ∈ K := by simp [K, hx, hp]
              obtain ⟨y, hy, hmax⟩ := Finset.exists_max_image K
                (fun y => b y - charge (price D feas T A y)) ⟨x, hxK⟩
              have he : K.filter (fun y => ∀ z ∈ K,
                  b z - charge (price D feas T A z) ≤ b y - charge (price D feas T A y)) = ∅ :=
                (hpick_none _).mp hn
              have hym : y ∈ K.filter (fun y => ∀ z ∈ K,
                  b z - charge (price D feas T A z) ≤ b y - charge (price D feas T A y)) :=
                Finset.mem_filter.mpr ⟨hy, hmax⟩
              rw [he] at hym
              exact Finset.notMem_empty y hym
            have hstage_feasible : ∀ (feas : Finset α → Prop) (T : Finset α → α → ℝ),
                feas ∅ → ∀ (b : α → ℝ) (k : ℕ), feas (mStage D feas T owner b k) := by
              intro feas T hempty b k
              induction k with
              | zero => exact hempty
              | succ k ih =>
                rw [mStage]
                split_ifs with hk
                · split
                  next x he => exact (hprice feas T _ x (b x) (hchoice feas T _ _ b x he).2.1).1
                  next he => exact ih
                · exact ih
            have hchoice_congr : ∀ (feas : Finset α → Prop) (T : Finset α → α → ℝ)
                (A : Finset α) (i : Fin n) (b v : α → ℝ),
                (∀ x, owner x = i → b x = v x) →
                bidderChoice D feas T owner A i b = bidderChoice D feas T owner A i v := by
              intro feas T A i b v he
              unfold bidderChoice
              apply congrArg pickFirst
              ext x
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              constructor
              · rintro ⟨⟨hox, hpx⟩, hm⟩
                refine ⟨⟨hox, ?_⟩, ?_⟩
                · rwa [← he x hox]
                · intro y hy
                  have hyb : owner y = i ∧ price D feas T A y ≤ (b y : WithTop ℝ) := by
                    simpa only [he y hy.1] using hy
                  simpa only [he x hox, he y hy.1] using hm y hyb
              · rintro ⟨⟨hox, hpx⟩, hm⟩
                refine ⟨⟨hox, ?_⟩, ?_⟩
                · rwa [he x hox]
                · intro y hy
                  have hyv : owner y = i ∧ price D feas T A y ≤ (v y : WithTop ℝ) := by
                    simpa only [he y hy.1] using hy
                  simpa only [he x hox, he y hy.1] using hm y hyv
            have hstage_congr : ∀ (feas : Finset α → Prop) (T : Finset α → α → ℝ)
                (i : Fin n) (b v : α → ℝ),
                (∀ x, owner x ≠ i → b x = v x) →
                ∀ k ≤ (i : ℕ), mStage D feas T owner b k = mStage D feas T owner v k := by
              intro feas T i b v he k
              induction k with
              | zero => simp [mStage]
              | succ k ih =>
                intro hk
                have hki : k < (i : ℕ) := by omega
                have hkn : k < n := lt_trans hki i.isLt
                have hc := hchoice_congr feas T (mStage D feas T owner v k) ⟨k, hkn⟩ b v
                  (fun x hx => he x (by intro hh; have hhval := congrArg Fin.val (hx.symm.trans hh); change k = (i : ℕ) at hhval; omega))
                simp only [mStage, dif_pos hkn, ih (by omega), hc]
            have hstage_filter : ∀ (feas : Finset α → Prop) (T : Finset α → α → ℝ)
                (b : α → ℝ) (i : Fin n) (k : ℕ),
                (mStage D feas T owner b k).filter (fun x => owner x = i) =
                  if (i : ℕ) < k then
                    (bidderChoice D feas T owner (mStage D feas T owner b i) i b).toFinset
                  else ∅ := by
              intro feas T b i k
              induction k with
              | zero => simp [mStage]
              | succ k ih =>
                by_cases hkn : k < n
                · by_cases hki : k = (i : ℕ)
                  · subst k
                    have hprev : (mStage D feas T owner b i).filter (fun x => owner x = i) = ∅ := by
                      rw [ih]
                      simp
                    rw [mStage, dif_pos i.isLt]
                    have hei : (⟨(i : ℕ), i.isLt⟩ : Fin n) = i := Fin.eta i i.isLt
                    rw [hei]
                    cases hc : bidderChoice D feas T owner (mStage D feas T owner b i) i b with
                    | none => simp [hprev]
                    | some x =>
                      have hox := (hchoice feas T _ i b x hc).1
                      simp [Finset.filter_insert, hox, hprev]
                  · have hlt : ((i : ℕ) < k + 1) = ((i : ℕ) < k) := by apply propext; omega
                    rw [mStage, dif_pos hkn]
                    cases hc : bidderChoice D feas T owner (mStage D feas T owner b k) ⟨k, hkn⟩ b with
                    | none => simpa only [hlt] using ih
                    | some x =>
                      have hox : owner x ≠ i := by
                        intro he
                        have hh := congrArg Fin.val ((hchoice feas T _ _ b x hc).1.symm.trans he)
                        change k = (i : ℕ) at hh
                        exact hki hh
                      simpa only [Finset.filter_insert, hox, if_false, hlt] using ih
                · have hik : (i : ℕ) < k := lt_of_lt_of_le i.isLt (Nat.le_of_not_gt hkn)
                  simpa [mStage, hkn, hik, Nat.lt_succ_of_lt hik] using ih
            have hutility : ∀ (feas : Finset α → Prop) (T : Finset α → α → ℝ)
                (i : Fin n) (v b : α → ℝ),
                (mechM D feas T owner).utility owner i v b =
                  match bidderChoice D feas T owner (mStage D feas T owner b i) i b with
                  | none => 0
                  | some x => v x - charge (price D feas T (mStage D feas T owner b i) x) := by
              intro feas T i v b
              unfold BMech.utility BMech.valueOf
              change (∑ x ∈ (mStage D feas T owner b n).filter (fun x => owner x = i), v x) - _ = _
              rw [hstage_filter, if_pos i.isLt]
              cases hc : bidderChoice D feas T owner (mStage D feas T owner b i) i b <;>
                simp [mechM, hc]
            have hdsic : ∀ (feas : Finset α → Prop) (T : Finset α → α → ℝ)
                (i : Fin n) (v b : α → ℝ),
                (∀ x, owner x ≠ i → b x = v x) →
                (mechM D feas T owner).utility owner i v b ≤
                  (mechM D feas T owner).utility owner i v v := by
              intro feas T i v b he
              have hs := hstage_congr feas T i b v he i le_rfl
              rw [hutility, hutility, hs]
              cases hb : bidderChoice D feas T owner (mStage D feas T owner v i) i b with
              | none =>
                cases hv : bidderChoice D feas T owner (mStage D feas T owner v i) i v with
                | none => exact le_rfl
                | some x =>
                  have hpx := (hprice feas T _ x (v x) (hchoice feas T _ _ v x hv).2.1).2
                  dsimp
                  linarith
              | some x =>
                have hx := hchoice feas T _ _ b x hb
                have hfinite : price D feas T (mStage D feas T owner v i) x ≠ ⊤ :=
                  ne_top_of_le_ne_top WithTop.coe_ne_top hx.2.1
                obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp hfinite
                have hcharge : charge (price D feas T (mStage D feas T owner v i) x) = r := by
                  rw [← hr]
                  simp [charge]
                cases hv : bidderChoice D feas T owner (mStage D feas T owner v i) i v with
                | none =>
                  have hnot := hchoice_none feas T _ i v hv x hx.1
                  rw [← hr] at hnot
                  have hrv : v x < r := by simpa using hnot
                  dsimp
                  linarith
                | some y =>
                  by_cases hpv : price D feas T (mStage D feas T owner v i) x ≤ (v x : WithTop ℝ)
                  · exact (hchoice feas T _ _ v y hv).2.2 x hx.1 hpv
                  · have hpy := (hprice feas T _ y (v y) (hchoice feas T _ _ v y hv).2.1).2
                    rw [← hr] at hpv
                    have hrv : v x < r := by simpa using hpv
                    dsimp
                    linarith
            letI : MeasurableSpace α := ⊤
            haveI : MeasurableSingletonClass α := ⟨fun _ => MeasurableSet.of_discrete⟩
            letI : MeasurableSpace (Option α) := ⊤
            haveI : MeasurableSingletonClass (Option α) := ⟨fun _ => MeasurableSet.of_discrete⟩
            haveI : IsProbabilityMeasure (prior D) := by unfold prior; infer_instance
            have hchoice_meas : ∀ (feas : Finset α → Prop) (T : Finset α → α → ℝ)
                (A : Finset α) (i : Fin n), Measurable (bidderChoice D feas T owner A i) := by
              intro feas T A i
              have hprice_meas : ∀ x, Measurable (fun b : α → ℝ => price D feas T A x ≤ (b x : WithTop ℝ)) := by
                intro x
                by_cases htop : price D feas T A x = ⊤
                · simp [htop]
                · obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp htop
                  simp only [← hr, WithTop.coe_le_coe]
                  exact measurable_le.comp (measurable_const.prodMk (measurable_pi_apply x))
              let K : (α → ℝ) → Finset α := fun b => Finset.univ.filter (fun x =>
                owner x = i ∧ price D feas T A x ≤ (b x : WithTop ℝ))
              have hK : Measurable K := by
                rw [measurable_finset_iff]
                intro x
                simpa only [K, Finset.mem_filter, Finset.mem_univ, true_and] using
                  (measurable_const : Measurable (fun _ : α → ℝ => owner x = i)).and (hprice_meas x)
              unfold bidderChoice
              apply (measurable_of_countable pickFirst).comp
              rw [measurable_finset_iff]
              intro x
              have hx : Measurable (fun b => x ∈ K b) := (measurable_finset_mem x).comp hK
              have hm : Measurable (fun b => ∀ y, y ∈ K b →
                  b y - charge (price D feas T A y) ≤ b x - charge (price D feas T A x)) := by
                apply Measurable.forall
                intro y
                apply ((measurable_finset_mem y).comp hK).imp
                exact measurable_le.comp (((measurable_pi_apply y).sub measurable_const).prodMk
                  ((measurable_pi_apply x).sub measurable_const))
              simpa only [K, Finset.mem_filter] using hx.and hm
            have hstage_meas : ∀ (feas : Finset α → Prop) (T : Finset α → α → ℝ) (k : ℕ),
                Measurable (fun b => mStage D feas T owner b k) := by
              intro feas T k
              induction k with
              | zero => exact measurable_const
              | succ k ih =>
                by_cases hk : k < n
                · have hj : Measurable (fun q : Finset α × (α → ℝ) =>
                      bidderChoice D feas T owner q.1 ⟨k, hk⟩ q.2) :=
                    measurable_from_prod_countable_right (fun A => hchoice_meas feas T A ⟨k, hk⟩)
                  have hc := hj.comp (ih.prodMk measurable_id)
                  have hm := (measurable_of_countable (fun q : Finset α × Option α =>
                    match q.2 with | none => q.1 | some x => insert x q.1)).comp (ih.prodMk hc)
                  convert hm using 1
                  funext b
                  dsimp only [Function.comp_def, Prod.fst, Prod.snd, id_eq]
                  rw [mStage, dif_pos hk]
                  cases bidderChoice D feas T owner (mStage D feas T owner b k) ⟨k, hk⟩ b <;> rfl
                · simpa only [mStage, dif_neg hk] using ih
            have hpay_meas : ∀ (feas : Finset α → Prop) (T : Finset α → α → ℝ) (i : Fin n),
                Measurable (fun b => (mechM D feas T owner).pay b i) := by
              intro feas T i
              have hs := hstage_meas feas T i
              have hj : Measurable (fun q : Finset α × (α → ℝ) =>
                  bidderChoice D feas T owner q.1 i q.2) :=
                measurable_from_prod_countable_right (fun A => hchoice_meas feas T A i)
              have hc := hj.comp (hs.prodMk measurable_id)
              have hm := (measurable_of_countable (fun q : Finset α × Option α =>
                match q.2 with | none => (0 : ℝ) | some x => charge (price D feas T q.1 x))).comp
                  (hs.prodMk hc)
              convert hm using 1
              funext b
              dsimp only [Function.comp_def, Prod.fst, Prod.snd, id_eq, mechM]
              cases bidderChoice D feas T owner (mStage D feas T owner b i) i b <;> rfl
            have hpay_int : ∀ (feas : Finset α → Prop) (T : Finset α → α → ℝ) (i : Fin n),
                Integrable (fun b => (mechM D feas T owner).pay b i) (prior D) := by
              intro feas T i
              let f : Finset α × Option α → ℝ := fun q =>
                match q.2 with | none => 0 | some x => charge (price D feas T q.1 x)
              obtain ⟨C, hC⟩ := (Set.finite_range (fun q => ‖f q‖)).bddAbove
              apply Integrable.of_bound (hpay_meas feas T i).aestronglyMeasurable C
              apply Filter.Eventually.of_forall
              intro b
              apply hC
              refine ⟨(mStage D feas T owner b i,
                bidderChoice D feas T owner (mStage D feas T owner b i) i b), ?_⟩
              cases hc : bidderChoice D feas T owner (mStage D feas T owner b i) i b <;> simp [f, mechM, hc]
            have htruthful : ∀ (feas : Finset α → Prop) (T : Finset α → α → ℝ),
                feas ∅ → IsTruthfulIR D feas owner (mechM D feas T owner) := by
              intro feas T hempty
              constructor
              · intro v hv
                exact hstage_feasible feas T hempty v n
              · intro v hv i b hb he
                exact hdsic feas T i v b he
              · intro v hv i x hx hox
                have hmem : x ∈ (mStage D feas T owner v n).filter (fun x => owner x = i) :=
                  Finset.mem_filter.mpr ⟨hx, hox⟩
                rw [hstage_filter, if_pos i.isLt] at hmem
                cases hc : bidderChoice D feas T owner (mStage D feas T owner v i) i v with
                | none => simp [hc] at hmem
                | some y =>
                  have hxy : x = y := by simpa [hc] using hmem
                  subst y
                  simpa only [mechM, hc] using (hprice feas T _ x (v x) (hchoice feas T _ _ v x hc).2.1).2
              · intro v hv i he
                change (mStage D feas T owner v n).filter (fun x => owner x = i) = ∅ at he
                rw [hstage_filter, if_pos i.isLt] at he
                cases hc : bidderChoice D feas T owner (mStage D feas T owner v i) i v with
                | none => simp [mechM, hc]
                | some x => simp [hc] at he
              · intro x
                exact measurableSet_setOf.mpr ((measurable_finset_mem x).comp (hstage_meas feas T n))
              · exact hpay_meas feas T
              · exact hpay_int feas T
            have hcdf : ∀ (x : α) (v : ℝ), 0 ≤ (D x).cdf v ∧ (D x).cdf v ≤ 1 := by
              intro x v
              exact ⟨measureReal_nonneg, measureReal_le_one⟩
            have hphi_le : ∀ (x : α) (v : ℝ), v ∈ (D x).I → (D x).phi v ≤ v := by
              intro x v hv
              have hf := (D x).f_pos v hv
              unfold ValueDist.phi
              exact sub_le_self _ (div_nonneg (sub_nonneg.mpr (hcdf x v).2) hf.le)
            have hinv_bdd : ∀ (x : α) (t : ℝ), BddBelow {v | v ∈ (D x).I ∧ t ≤ (D x).phi v} := by
              intro x t
              exact ⟨t, fun v hv => hv.2.trans (hphi_le x v hv.1)⟩
            have hinv_lower : ∀ (x : α) (t : ℝ), (t : WithTop ℝ) ≤ (D x).phiInv t := by
              intro x t
              unfold ValueDist.phiInv
              split_ifs with h
              · exact WithTop.coe_le_coe.mpr (le_csInf h (fun v hv => hv.2.trans (hphi_le x v hv.1)))
              · exact le_top
            have hinv_le : ∀ (x : α) (t v : ℝ), v ∈ (D x).I → t ≤ (D x).phi v →
                (D x).phiInv t ≤ (v : WithTop ℝ) := by
              intro x t v hv ht
              have hn : {z | z ∈ (D x).I ∧ t ≤ (D x).phi z}.Nonempty := ⟨v, hv, ht⟩
              simp only [ValueDist.phiInv, if_pos hn]
              exact WithTop.coe_le_coe.mpr (csInf_le (hinv_bdd x t) ⟨hv, ht⟩)
            have hlt_inv : ∀ (x : α) (t v : ℝ), v ∈ (D x).I →
                (D x).phiInv t < (v : WithTop ℝ) → t ≤ (D x).phi v := by
              intro x t v hv hlt
              unfold ValueDist.phiInv at hlt
              split_ifs at hlt with hn
              · have hs : sInf {z | z ∈ (D x).I ∧ t ≤ (D x).phi z} < v :=
                  WithTop.coe_lt_coe.mp hlt
                obtain ⟨z, hz, hzv⟩ := exists_lt_of_csInf_lt hn hs
                exact hz.2.trans (hreg x hz.1 hv hzv.le)
              · simp at hlt
            have hsupport : ∀ (x : α), ∀ᵐ v ∂(D x).law, v ∈ (D x).I := by
              intro x
              exact (withDensity_absolutelyContinuous (volume.restrict (D x).I)
                (fun v => ENNReal.ofReal ((D x).f v))).ae_le
                (ae_restrict_mem (D x).I_interval.measurableSet)
            have hnoatoms : ∀ (x : α), NullSingletonClass (D x).law := by
              intro x
              unfold ValueDist.law
              infer_instance
            have hprior_support : ∀ᵐ v ∂prior D, v ∈ typeSpace D := by
              have he : ∀ x, ∀ᵐ v ∂prior D, v x ∈ (D x).I := by
                intro x
                exact (measurePreserving_eval (fun x => (D x).law) x).quasiMeasurePreserving.ae (hsupport x)
              exact (Filter.eventually_all.mpr he)
            have hwlaw_map : (prior D).map (fun v x => max ((D x).phi (v x)) 0) =
                Measure.pi (fun x => (D x).wLaw) := by
              exact Measure.pi_map_pi (fun x => ((D x).measurable_phi.max measurable_const).aemeasurable)
            have hw_nonneg : ∀ x, ∀ᵐ w ∂(D x).wLaw, 0 ≤ w := by
              intro x
              rw [ValueDist.wLaw]
              exact ae_map_iff ((D x).measurable_phi.max measurable_const).aemeasurable
                (by measurability) |>.mpr (Filter.Eventually.of_forall (fun v => le_max_right _ _))
            have hinv_ae : ∀ (x : α) (t : ℝ), ∀ᵐ (v : ℝ) ∂(D x).law,
                ((D x).phiInv t ≤ (v : WithTop ℝ) ↔ t ≤ (D x).phi v) := by
              intro x t
              haveI := hnoatoms x
              by_cases htop : (D x).phiInv t = ⊤
              · filter_upwards [hsupport x] with v hv
                constructor
                · intro h
                  simp [htop] at h
                · intro h
                  have hh := hinv_le x t v hv h
                  simp [htop] at hh
              · obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp htop
                filter_upwards [hsupport x, (D x).law.ae_ne r] with v hv hne
                refine ⟨?_, hinv_le x t v hv⟩
                intro h
                apply hlt_inv x t v hv
                rw [← hr] at h ⊢
                exact WithTop.coe_lt_coe.mpr (lt_of_le_of_ne (WithTop.coe_le_coe.mp h) (Ne.symm hne))
            have htail_cdf : ∀ x r, (D x).law.real (Set.Ioi r) = 1 - (D x).cdf r := by
              intro x r
              simpa only [Set.compl_Iic, ValueDist.cdf] using
                (probReal_compl_eq_one_sub (μ := (D x).law) measurableSet_Iic)
            have htrade : ∀ x (p : WithTop ℝ),
                (D x).law.real {v | p ≤ (v : WithTop ℝ)} = 1 - cdfTop (D x) p := by
              intro x p
              haveI := hnoatoms x
              by_cases htop : p = ⊤
              · simp [htop, cdfTop]
              · obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp htop
                rw [← hr]
                simp only [WithTop.coe_le_coe, cdfTop]
                change (D x).law.real (Set.Ici r) = 1 - (D x).cdf r
                rw [← measureReal_congr (Ioi_ae_eq_Ici (μ := (D x).law))]
                exact htail_cdf x r
            have hposted_payment : ∀ x (r : ℝ),
                (∫ v, if r ≤ v then r else 0 ∂(D x).law) = r * (1 - (D x).cdf r) := by
              intro x r
              haveI := hnoatoms x
              have hm : (D x).law.real (Set.Ici r) = 1 - (D x).cdf r := by
                exact (measureReal_congr (Ioi_ae_eq_Ici (μ := (D x).law))).symm.trans (htail_cdf x r)
              have hh := integral_indicator_const (μ := (D x).law) (s := Set.Ici r) r measurableSet_Ici
              simpa only [Set.indicator, Set.mem_Ici, smul_eq_mul, hm, mul_comm] using hh
            let g : α → ℝ → ℝ := fun x => (D x).I.indicator (D x).f
            have hg_meas : ∀ x, Measurable (g x) := by
              intro x
              exact (D x).f_measurable.indicator (D x).I_interval.measurableSet
            have hg_nonneg : ∀ x v, 0 ≤ g x v := by
              intro x v
              by_cases hv : v ∈ (D x).I
              · simpa [g, hv] using ((D x).f_pos v hv).le
              · simp [g, hv]
            have hlaw_density : ∀ x, (D x).law = volume.withDensity (fun v => ENNReal.ofReal (g x v)) := by
              intro x
              rw [ValueDist.law, ← withDensity_indicator (D x).I_interval.measurableSet]
              congr 1
              ext v
              by_cases hv : v ∈ (D x).I <;> simp [g, hv]
            have hg_int : ∀ x, Integrable (g x) volume := by
              intro x
              have hi : Integrable (fun _ : ℝ => (1 : ℝ)) (D x).law := integrable_const 1
              rw [hlaw_density, integrable_withDensity_iff ((hg_meas x).ennreal_ofReal)
                (Filter.Eventually.of_forall (fun v => ENNReal.ofReal_lt_top))] at hi
              simpa only [one_mul, ENNReal.toReal_ofReal (hg_nonneg x _)] using hi
            have hintegral_density : ∀ x (f : ℝ → ℝ),
                (∫ v, f v ∂(D x).law) = ∫ v, g x v * f v := by
              intro x f
              rw [hlaw_density, integral_withDensity_eq_integral_toReal_smul ((hg_meas x).ennreal_ofReal)
                (Filter.Eventually.of_forall (fun v => ENNReal.ofReal_lt_top))]
              simp only [ENNReal.toReal_ofReal (hg_nonneg x _), smul_eq_mul]
            have hcdf_integral : ∀ x r, (D x).cdf r = ∫ v in Set.Iic r, g x v := by
              intro x r
              have hh := integral_indicator_const (μ := (D x).law) (s := Set.Iic r) (1 : ℝ) measurableSet_Iic
              simp only [smul_eq_mul, mul_one] at hh
              rw [hintegral_density] at hh
              change (∫ v, g x v * (Set.Iic r).indicator (fun _ => 1) v) = (D x).cdf r at hh
              rw [← integral_indicator measurableSet_Iic]
              rw [← hh]
              apply integral_congr_ae
              apply Filter.Eventually.of_forall
              intro v
              by_cases hv : v ∈ Set.Iic r <;> simp [Set.indicator, hv]
            have hcdf_diff : ∀ x a b, (D x).cdf b - (D x).cdf a = ∫ v in a..b, g x v := by
              intro x a b
              rw [hcdf_integral, hcdf_integral]
              exact intervalIntegral.integral_Iic_sub_Iic (hg_int x).integrableOn (hg_int x).integrableOn
            have hcdf_ac : ∀ x a b, AbsolutelyContinuousOnInterval (D x).cdf a b := by
              intro x a b
              have hh : AbsolutelyContinuousOnInterval (fun r => ∫ v in a..r, g x v) a b :=
                (hg_int x).intervalIntegrable.absolutelyContinuousOnInterval_intervalIntegral (Set.left_mem_uIcc)
              have heq : (D x).cdf = fun r => (∫ v in a..r, g x v) + (D x).cdf a := by
                funext r
                linarith [hcdf_diff x a r]
              rw [heq]
              exact hh.fun_add ((LipschitzWith.const _).lipschitzOnWith.absolutelyContinuousOnInterval)
            have hcdf_deriv : ∀ x, ∀ᵐ v : ℝ, HasDerivAt (D x).cdf (g x v) v := by
              intro x
              have hh := LocallyIntegrable.ae_hasDerivAt_integral ((hg_int x).locallyIntegrable)
              have heq : (D x).cdf = fun r => (∫ v in (0 : ℝ)..r, g x v) + (D x).cdf 0 := by
                funext r
                linarith [hcdf_diff x 0 r]
              filter_upwards [hh] with v hv
              rw [heq]
              exact (hv 0).add_const _
            let Rfun : α → ℝ → ℝ := fun x v => v * (1 - (D x).cdf v)
            have hRfun_ac : ∀ x a b, AbsolutelyContinuousOnInterval (Rfun x) a b := by
              intro x a b
              exact LipschitzWith.id.lipschitzOnWith.absolutelyContinuousOnInterval.fun_mul
                ((LipschitzWith.const (1 : ℝ)).lipschitzOnWith.absolutelyContinuousOnInterval.fun_sub (hcdf_ac x a b))
            have hRfun_deriv : ∀ x, ∀ᵐ v : ℝ, deriv (Rfun x) v =
                (1 - (D x).cdf v) - v * g x v := by
              intro x
              filter_upwards [hcdf_deriv x] with v hv
              have hh := (hasDerivAt_id v).mul ((hasDerivAt_const v (1 : ℝ)).sub hv)
              have he : 1 * (1 - (D x).cdf v) + v * (0 - g x v) =
                  (1 - (D x).cdf v) - v * g x v := by ring
              have heq : Rfun x = id * ((fun _ : ℝ => 1) - (D x).cdf) := by
                funext r
                rfl
              rw [heq, hh.deriv]
              simp only [Pi.sub_apply, id_eq, one_mul, zero_sub, mul_neg, sub_eq_add_neg]
              ring
            have htail_zero : ∀ x a v, a ∈ (D x).I → a ≤ v → v ∉ (D x).I →
                (D x).law.real (Set.Ioi v) = 0 := by
              intro x a v ha hav hv
              have hem : Set.Ioi v ∩ (D x).I = ∅ := by
                apply Set.eq_empty_iff_forall_notMem.mpr
                intro z hz
                exact hv ((D x).I_interval.out ha hz.2 ⟨hav, hz.1.le⟩)
              have hm : (D x).law (Set.Ioi v) = 0 := by
                apply withDensity_absolutelyContinuous (volume.restrict (D x).I) (fun z => ENNReal.ofReal ((D x).f z))
                rw [Measure.restrict_apply measurableSet_Ioi, hem]
                exact measure_empty
              simp [Measure.real_def, hm]
            have hphi_density : ∀ x a v, a ∈ (D x).I → 0 ≤ (D x).phi a → a ≤ v →
                g x v * max ((D x).phi v) 0 = v * g x v - (1 - (D x).cdf v) := by
              intro x a v ha hpa hav
              by_cases hv : v ∈ (D x).I
              · have hpv : 0 ≤ (D x).phi v := hpa.trans (hreg x ha hv hav)
                have hf : (D x).f v ≠ 0 := ((D x).f_pos v hv).ne'
                rw [max_eq_left hpv]
                dsimp only [g]
                rw [Set.indicator_of_mem hv]
                unfold ValueDist.phi
                field_simp
              · have ht : 1 - (D x).cdf v = 0 := by rw [← htail_cdf]; exact htail_zero x a v ha hav hv
                simp [g, hv, ht]
            have hset_density : ∀ x (s : Set ℝ) (hs : MeasurableSet s) (f : ℝ → ℝ),
                (∫ v in s, f v ∂(D x).law) = ∫ v in s, g x v * f v := by
              intro x s hs f
              rw [← integral_indicator hs, hintegral_density, ← integral_indicator hs]
              apply integral_congr_ae
              apply Filter.Eventually.of_forall
              intro v
              by_cases hv : v ∈ s <;> simp [Set.indicator, hv]
            have hvirtual_interval : ∀ x a b, a ∈ (D x).I → 0 ≤ (D x).phi a → a ≤ b →
                (∫ v in a..b, max ((D x).phi v) 0 ∂(D x).law) = Rfun x a - Rfun x b := by
              intro x a b ha hpa hab
              have hh := (hRfun_ac x a b).integral_deriv_eq_sub
              have he : (∫ v in a..b, max ((D x).phi v) 0 ∂(D x).law) =
                  -(∫ v in a..b, deriv (Rfun x) v) := by
                rw [intervalIntegral.integral_of_le hab, hset_density x (Set.Ioc a b) measurableSet_Ioc,
                  ← intervalIntegral.integral_of_le hab, ← intervalIntegral.integral_neg]
                apply intervalIntegral.integral_congr_ae
                filter_upwards [hRfun_deriv x] with v hv hvab
                have hav : a ≤ v := le_of_lt (by simpa only [min_eq_left hab] using hvab.1)
                rw [hphi_density x a v ha hpa hav, hv]
                ring
              linarith
            have hclip_below : ∀ x a, IntegrableOn (fun v => max ((D x).phi v) 0) (Set.Iic a) (D x).law := by
              intro x a
              apply Integrable.of_bound ((D x).measurable_phi.max measurable_const).aestronglyMeasurable (max a 0)
              filter_upwards [ae_restrict_of_ae (hsupport x), ae_restrict_mem measurableSet_Iic] with v hv hva
              rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
              exact max_le_max ((hphi_le x v hv).trans hva) le_rfl
            have hclip_int : ∀ x, Integrable (fun v => max ((D x).phi v) 0) (D x).law := by
              intro x
              by_cases hex : ∃ a, a ∈ (D x).I ∧ 0 ≤ (D x).phi a
              · obtain ⟨a, ha, hpa⟩ := hex
                have ha0 : 0 ≤ a := hpa.trans (hphi_le x a ha)
                have hlocal : ∀ b, IntegrableOn (fun v => max ((D x).phi v) 0) (Set.Ioc a b) (D x).law := by
                  intro b
                  exact (hclip_below x b).mono_set Set.Ioc_subset_Iic_self
                have hbound : ∀ᶠ b : ℝ in Filter.atTop,
                    (∫ v in a..b, ‖max ((D x).phi v) 0‖ ∂(D x).law) ≤ Rfun x a := by
                  filter_upwards [Filter.eventually_ge_atTop a] with b hab
                  have he : (fun v => ‖max ((D x).phi v) 0‖) = fun v => max ((D x).phi v) 0 := by
                    funext v
                    exact Real.norm_of_nonneg (le_max_right _ _)
                  rw [he, hvirtual_interval x a b ha hpa hab]
                  have hb0 : 0 ≤ Rfun x b := mul_nonneg (ha0.trans hab) (sub_nonneg.mpr (hcdf x b).2)
                  linarith
                have hupper : IntegrableOn (fun v => max ((D x).phi v) 0) (Set.Ioi a) (D x).law :=
                  integrableOn_Ioi_of_intervalIntegral_norm_bounded (μ := (D x).law)
                    (b := fun b : ℝ => b) (l := Filter.atTop) (Rfun x a) a hlocal Filter.tendsto_id hbound
                have hall := (hclip_below x a).union hupper
                simpa only [Set.Iic_union_Ioi, integrableOn_univ] using hall
              · have he : (fun v => max ((D x).phi v) 0) =ᵐ[(D x).law] 0 := by
                  filter_upwards [hsupport x] with v hv
                  have hn : ¬ 0 ≤ (D x).phi v := fun hp => hex ⟨v, hv, hp⟩
                  exact max_eq_right (le_of_not_ge hn)
                exact (integrable_zero ℝ ℝ (D x).law).congr he.symm
            have hw_int : ∀ x, Integrable (fun w : ℝ => w) (D x).wLaw := by
              intro x
              rw [ValueDist.wLaw]
              exact (integrable_map_measure measurable_id.aestronglyMeasurable
                ((D x).measurable_phi.max measurable_const).aemeasurable).mpr (hclip_int x)
            have hw_coord_int : ∀ x, Integrable (fun w : α → ℝ => w x) (Measure.pi (fun x => (D x).wLaw)) := by
              intro x
              exact (measurePreserving_eval (fun x => (D x).wLaw) x).integrable_comp_of_integrable (hw_int x)
            have hwt_int : ∀ S : Finset α,
                Integrable (fun w => Single.wt w S) (Measure.pi (fun x => (D x).wLaw)) := by
              intro S
              exact integrable_finset_sum S (fun x hx => hw_coord_int x)
            have hmax_int : ∀ (S : Finset (Finset α)) (hn : S.Nonempty),
                Integrable (fun w => S.sup' hn (Single.wt w)) (Measure.pi (fun x => (D x).wLaw)) := by
              intro S
              induction S using Finset.induction_on with
              | empty => intro hn; simp at hn
              | @insert A S hnot ih =>
                intro hn
                by_cases hs : S.Nonempty
                · have he : (fun w => (insert A S).sup' hn (Single.wt w)) =
                      fun w => max (Single.wt w A) (S.sup' hs (Single.wt w)) := by
                    funext w
                    exact Finset.sup'_insert hs _
                  rw [he]
                  convert (hwt_int A).sup (ih hs) using 1
                  funext w
                  rfl
                · have he : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
                  subst S
                  simpa using hwt_int A
            have hopt_int : ∀ M : Matroid α,
                Integrable (Single.optW M) (Measure.pi (fun x => (D x).wLaw)) := by
              intro M
              exact hmax_int (Single.indepSets M) (Single.indepSets_nonempty M)
            have hinteropt_int : ∀ (p : ℕ) (M : Fin p → Matroid α),
                Integrable (Inter.OPT M) (Measure.pi (fun x => (D x).wLaw)) := by
              intro p M
              exact hmax_int _ _
            have hclip_opt : ∀ (feas : Finset α → Prop) (hempty : feas ∅)
                (hdown : ∀ S T, T ⊆ S → feas S → feas T) (w : α → ℝ),
                let K := Finset.univ.filter feas
                let hn : K.Nonempty := ⟨∅, by simp [K, hempty]⟩
                K.sup' hn (Single.wt w) = K.sup' hn (Single.wt (fun x => max (w x) 0)) := by
              intro feas hempty hdown w
              dsimp only
              apply le_antisymm
              · apply Finset.sup'_le
                intro S hS
                refine le_trans ?_ (Finset.le_sup' (Single.wt (fun x => max (w x) 0)) hS)
                exact Finset.sum_le_sum (fun x hx => le_max_left _ _)
              · apply Finset.sup'_le
                intro S hS
                let T := S.filter (fun x => 0 ≤ w x)
                have hT : T ∈ Finset.univ.filter feas := by
                  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                    hdown S T (Finset.filter_subset _ _) (Finset.mem_filter.mp hS).2⟩
                have he : Single.wt (fun x => max (w x) 0) S = Single.wt w T := by
                  unfold Single.wt
                  dsimp only [T]
                  rw [Finset.sum_filter]
                  apply Finset.sum_congr rfl
                  intro x hx
                  by_cases hw : 0 ≤ w x
                  · simp [hw, max_eq_left hw]
                  · simp [hw, max_eq_right (le_of_not_ge hw)]
                rw [he]
                exact Finset.le_sup' (Single.wt w) hT
            have hsingle_clip_opt : ∀ (M : Matroid α) (w : α → ℝ),
                Single.optW M w = Single.optW M (fun x => max (w x) 0) := by
              intro M w
              exact hclip_opt (fun S => M.Indep (↑S : Set α)) (by simp)
                (fun S T hTS hS => hS.subset (by exact_mod_cast hTS)) w
            have hinter_clip_opt : ∀ (p : ℕ) (M : Fin p → Matroid α) (w : α → ℝ),
                Inter.OPT M w = Inter.OPT M (fun x => max (w x) 0) := by
              intro p M w
              exact hclip_opt (Inter.IsIndep M) (fun j => by simp)
                (fun S T hTS hS j => (hS j).subset (by exact_mod_cast hTS)) w
            have hmp : MeasurePreserving (fun v x => max ((D x).phi (v x)) 0)
                (prior D) (Measure.pi (fun x => (D x).wLaw)) := by
              refine ⟨?_, hwlaw_map⟩
              exact measurable_pi_lambda _ (fun x => ((D x).measurable_phi.comp (measurable_pi_apply x)).max measurable_const)
            have hvirtual_opt_int : ∀ (M : Matroid α),
                Integrable (fun v => Single.optW M (fun x => (D x).phi (v x))) (prior D) := by
              intro M
              have hh := hmp.integrable_comp_of_integrable (hopt_int M)
              have he : (fun v : α → ℝ => Single.optW M (fun x => (D x).phi (v x))) =
                  fun v : α → ℝ => Single.optW M (fun x => max ((D x).phi (v x)) 0) := by
                funext v
                exact hsingle_clip_opt M _
              rw [he]
              simpa only [Function.comp_def] using hh
            have hinter_virtual_opt_int : ∀ (p : ℕ) (M : Fin p → Matroid α),
                Integrable (fun v => Inter.OPT M (fun x => (D x).phi (v x))) (prior D) := by
              intro p M
              have hh := hmp.integrable_comp_of_integrable (hinteropt_int p M)
              have he : (fun v : α → ℝ => Inter.OPT M (fun x => (D x).phi (v x))) =
                  fun v : α → ℝ => Inter.OPT M (fun x => max ((D x).phi (v x)) 0) := by
                funext v
                exact hinter_clip_opt p M _
              rw [he]
              simpa only [Function.comp_def] using hh
            have hclip_density_int : ∀ x, Integrable (fun v => g x v * max ((D x).phi v) 0) volume := by
              intro x
              have hh := hclip_int x
              rw [hlaw_density, integrable_withDensity_iff ((hg_meas x).ennreal_ofReal)
                (Filter.Eventually.of_forall (fun v => ENNReal.ofReal_lt_top))] at hh
              simpa only [ENNReal.toReal_ofReal (hg_nonneg x _), mul_comm] using hh
            have hclip_density_ge : ∀ x v,
                v * g x v - (1 - (D x).cdf v) ≤ g x v * max ((D x).phi v) 0 := by
              intro x v
              by_cases hv : v ∈ (D x).I
              · have hf : (D x).f v ≠ 0 := ((D x).f_pos v hv).ne'
                have he : v * g x v - (1 - (D x).cdf v) = g x v * (D x).phi v := by
                  simp only [g, Set.indicator_of_mem hv, ValueDist.phi]
                  field_simp
                rw [he]
                exact mul_le_mul_of_nonneg_left (le_max_left _ _) (hg_nonneg x v)
              · have ht : 0 ≤ 1 - (D x).cdf v := sub_nonneg.mpr (hcdf x v).2
                simpa [g, hv] using neg_nonpos.mpr ht
            have hcurve_interval_le : ∀ x a b, a ≤ b →
                Rfun x a - Rfun x b ≤ ∫ v in a..b, max ((D x).phi v) 0 ∂(D x).law := by
              intro x a b hab
              have he : Rfun x a - Rfun x b = ∫ v in a..b, -deriv (Rfun x) v := by
                rw [intervalIntegral.integral_neg, (hRfun_ac x a b).integral_deriv_eq_sub]
                ring
              have heR : (∫ v in a..b, max ((D x).phi v) 0 ∂(D x).law) =
                  ∫ v in a..b, g x v * max ((D x).phi v) 0 := by
                rw [intervalIntegral.integral_of_le hab,
                  hset_density x (Set.Ioc a b) measurableSet_Ioc, ← intervalIntegral.integral_of_le hab]
              rw [he, heR]
              apply intervalIntegral.integral_mono_ae_restrict hab (hRfun_ac x a b).intervalIntegrable_deriv.neg
                (hclip_density_int x).intervalIntegrable
              filter_upwards [ae_restrict_of_ae (hRfun_deriv x), ae_restrict_mem measurableSet_Icc] with v hv hvab
              simp only [Pi.neg_apply]
              rw [hv]
              have hh := hclip_density_ge x v
              linarith
            have hposted_virtual_bound : ∀ x a,
                a * (1 - (D x).cdf a) ≤ ∫ v in Set.Ioi a, max ((D x).phi v) 0 ∂(D x).law := by
              intro x a
              have hlim := intervalIntegral_tendsto_integral_Ioi (μ := (D x).law) a
                (hclip_int x).integrableOn (Filter.tendsto_id : Filter.Tendsto (fun b : ℝ => b) Filter.atTop Filter.atTop)
              have hRlim : Filter.Tendsto (Rfun x) Filter.atTop (nhds 0) := by
                simpa only [Rfun, ← htail_cdf] using htail x
              have hrhs : Filter.Tendsto (fun b => Rfun x a - Rfun x b) Filter.atTop (nhds (Rfun x a)) := by
                simpa using tendsto_const_nhds.sub hRlim
              apply le_of_tendsto_of_tendsto hrhs hlim
              filter_upwards [Filter.eventually_ge_atTop a] with b hab
              exact hcurve_interval_le x a b hab
            have hinverse_virtual_tail : ∀ (x : α) (t r : ℝ), 0 ≤ t →
                (D x).phiInv t = (r : WithTop ℝ) →
                (∫ v in Set.Ioi r, max ((D x).phi v) 0 ∂(D x).law) = r * (1 - (D x).cdf r) := by
              intro x t r ht hr
              let K := {v : ℝ | v ∈ (D x).I ∧ t ≤ (D x).phi v}
              have hK : K.Nonempty := by
                by_contra hn
                simp only [ValueDist.phiInv, show ¬ {v | v ∈ (D x).I ∧ t ≤ (D x).phi v}.Nonempty from hn,
                  if_false] at hr
                exact WithTop.top_ne_coe hr
              have hrs : sInf K = r := by
                have hh : (if K.Nonempty then ((sInf K : ℝ) : WithTop ℝ) else ⊤) = (r : WithTop ℝ) := hr
                rw [if_pos hK] at hh
                exact WithTop.coe_inj.mp hh
              have hdensity : ∀ v, r < v → g x v * max ((D x).phi v) 0 =
                  v * g x v - (1 - (D x).cdf v) := by
                intro v hrv
                obtain ⟨a, ha, hav⟩ := exists_lt_of_csInf_lt hK (by rwa [hrs])
                exact hphi_density x a v ha.1 (ht.trans ha.2) hav.le
              have hinterval : ∀ b, r ≤ b →
                  (∫ v in r..b, max ((D x).phi v) 0 ∂(D x).law) = Rfun x r - Rfun x b := by
                intro b hrb
                have hh := (hRfun_ac x r b).integral_deriv_eq_sub
                have he : (∫ v in r..b, max ((D x).phi v) 0 ∂(D x).law) =
                    -(∫ v in r..b, deriv (Rfun x) v) := by
                  rw [intervalIntegral.integral_of_le hrb, hset_density x (Set.Ioc r b) measurableSet_Ioc,
                    ← intervalIntegral.integral_of_le hrb, ← intervalIntegral.integral_neg]
                  apply intervalIntegral.integral_congr_ae
                  filter_upwards [hRfun_deriv x] with v hv hvab
                  have hrv : r < v := by simpa only [min_eq_left hrb] using hvab.1
                  rw [hdensity v hrv, hv]
                  ring
                linarith
              have hlim := intervalIntegral_tendsto_integral_Ioi (μ := (D x).law) r
                (hclip_int x).integrableOn (Filter.tendsto_id : Filter.Tendsto (fun b : ℝ => b) Filter.atTop Filter.atTop)
              have hRlim : Filter.Tendsto (Rfun x) Filter.atTop (nhds 0) := by
                simpa only [Rfun, ← htail_cdf] using htail x
              have hrhs : Filter.Tendsto (fun b => Rfun x r - Rfun x b) Filter.atTop (nhds (Rfun x r)) := by
                simpa using tendsto_const_nhds.sub hRlim
              have he : (fun b : ℝ => ∫ v in r..b, max ((D x).phi v) 0 ∂(D x).law) =ᶠ[Filter.atTop]
                  (fun b => Rfun x r - Rfun x b) := by
                filter_upwards [Filter.eventually_ge_atTop r] with b hrb
                exact hinterval b hrb
              exact tendsto_nhds_unique hlim (hrhs.congr' he.symm)
            have hreserve_virtual : ∀ (x : α) (t : ℝ), 0 ≤ t →
                (∫ v, if (D x).phiInv t ≤ (v : WithTop ℝ) then max ((D x).phi v) 0 else 0 ∂(D x).law) =
                ∫ v, if (D x).phiInv t ≤ (v : WithTop ℝ) then charge ((D x).phiInv t) else 0 ∂(D x).law := by
              intro x t ht
              haveI := hnoatoms x
              by_cases htop : (D x).phiInv t = ⊤
              · simp [htop]
              · obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp htop
                rw [← hr]
                simp only [WithTop.coe_le_coe, charge, WithTop.untopD_coe]
                rw [hposted_payment]
                rw [← hinverse_virtual_tail x t r ht hr.symm, ← integral_indicator measurableSet_Ioi]
                apply integral_congr_ae
                filter_upwards [(D x).law.ae_ne r] with v hv
                have he : (r ≤ v) ↔ r < v := ⟨fun h => lt_of_le_of_ne h (Ne.symm hv), le_of_lt⟩
                simp only [Set.indicator_apply, Set.mem_Ioi, he]
            have hbase : ∀ (M : Matroid α) (w : α → ℝ), M.IsBase (↑(Single.maxBase M w) : Set α) := by
              intro M w
              have hm := (Finset.exists_max_image (Single.bases M) (Single.wt w)
                (Single.bases_nonempty M)).choose_spec.1
              simpa only [Single.maxBase, Single.bases, Finset.mem_filter, Finset.mem_univ, true_and] using hm
            have hRsub : ∀ (M : Matroid α) (A : Finset α) (w : α → ℝ),
                Single.Rset M A w ⊆ Single.maxBase M w \ A := by
              intro M A w
              unfold Single.Rset
              split_ifs with hn
              · have hm := (Finset.exists_max_image (Single.remCands M A w) (Single.wt w) hn).choose_spec.1
                exact Finset.mem_powerset.mp (Finset.mem_filter.mp hm).1
              · exact Finset.empty_subset _
            have hRmax : ∀ (M : Matroid α) (A R : Finset α) (w : α → ℝ),
                R ∈ Single.remCands M A w → Single.wt w R ≤ Single.wt w (Single.Rset M A w) := by
              intro M A R w hR
              have hn : (Single.remCands M A w).Nonempty := ⟨R, hR⟩
              unfold Single.Rset
              rw [dif_pos hn]
              exact (Finset.exists_max_image (Single.remCands M A w) (Single.wt w) hn).choose_spec.2 R hR
            have hRmono : ∀ (M : Matroid α) (A : Finset α) (x : α) (w : α → ℝ),
                (∀ y, 0 ≤ w y) → Single.wt w (Single.Rset M (insert x A) w) ≤ Single.wt w (Single.Rset M A w) := by
              intro M A x w hw
              by_cases hn : (Single.remCands M (insert x A) w).Nonempty
              · let R' := Single.Rset M (insert x A) w
                have hmem : R' ∈ Single.remCands M (insert x A) w := by
                  dsimp [R', Single.Rset]
                  rw [dif_pos hn]
                  exact (Finset.exists_max_image _ _ hn).choose_spec.1
                have hbas : M.IsBase (↑(insert x A ∪ R') : Set α) := (Finset.mem_filter.mp hmem).2
                have hind : M.Indep (↑(A ∪ R') : Set α) := hbas.indep.subset (by
                  intro y hy
                  simp only [Finset.mem_coe, Finset.mem_union, Finset.mem_insert] at hy ⊢
                  exact hy.elim (fun h => Or.inl (Or.inr h)) Or.inr)
                obtain ⟨C, hCbase, hIC, hCI⟩ := hind.exists_isBase_subset_union_isBase (hbase M w)
                let Cfin := C.toFinset
                have hCfin : (↑Cfin : Set α) = C := by simp [Cfin]
                have hAC : A ⊆ Cfin := by
                  intro y hy
                  have hh := hIC (show y ∈ (↑(A ∪ R') : Set α) by simp [hy])
                  simpa [Cfin] using hh
                have hR'C : R' ⊆ Cfin := by
                  intro y hy
                  have hh := hIC (show y ∈ (↑(A ∪ R') : Set α) by simp [hy])
                  simpa [Cfin] using hh
                have hRsub' := hRsub M (insert x A) w
                have hCand : Cfin \ A ∈ Single.remCands M A w := by
                  apply Finset.mem_filter.mpr
                  refine ⟨Finset.mem_powerset.mpr ?_, ?_⟩
                  · intro y hy
                    rcases Finset.mem_sdiff.mp hy with ⟨hyC, hyA⟩
                    have hyCs : y ∈ C := by simpa [Cfin] using hyC
                    rcases hCI hyCs with hyI | hyB
                    · rcases Finset.mem_union.mp hyI with hyA' | hyR'
                      · exact (hyA hyA').elim
                      · exact Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp (hRsub' hyR')).1, hyA⟩
                    · exact Finset.mem_sdiff.mpr ⟨hyB, hyA⟩
                  · have heq : A ∪ (Cfin \ A) = Cfin := by
                      ext y
                      simp only [Finset.mem_union, Finset.mem_sdiff]
                      constructor
                      · intro h
                        exact h.elim (fun hy => hAC hy) And.left
                      · intro hy
                        by_cases hya : y ∈ A
                        · exact Or.inl hya
                        · exact Or.inr ⟨hy, hya⟩
                    rw [heq, hCfin]
                    exact hCbase
                have hRinc : R' ⊆ Cfin \ A := by
                  intro y hy
                  refine Finset.mem_sdiff.mpr ⟨hR'C hy, ?_⟩
                  have hh := (Finset.mem_sdiff.mp (hRsub' hy)).2
                  exact fun hya => hh (Finset.mem_insert_of_mem hya)
                have hwle : Single.wt w R' ≤ Single.wt w (Cfin \ A) :=
                  Finset.sum_le_sum_of_subset_of_nonneg hRinc (fun y hy hny => hw y)
                exact hwle.trans (hRmax M A (Cfin \ A) w hCand)
              · have he : Single.Rset M (insert x A) w = ∅ := by simp [Single.Rset, hn]
                rw [he]
                exact Finset.sum_nonneg (fun y hy => hw y)
            have hweights : ∀ᵐ w ∂Measure.pi (fun x => (D x).wLaw), ∀ x, 0 ≤ w x := by
              have he : ∀ x, ∀ᵐ w ∂Measure.pi (fun x => (D x).wLaw), 0 ≤ w x := by
                intro x
                exact (measurePreserving_eval (fun x => (D x).wLaw) x).quasiMeasurePreserving.ae (hw_nonneg x)
              exact Filter.eventually_all.mpr he
            have hkw_nonneg : ∀ (M : Matroid α) (A : Finset α) (x : α),
                0 ≤ Single.kwT M (fun x => (D x).wLaw) A x := by
              intro M A x
              apply mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)
              apply integral_nonneg_of_ae
              filter_upwards [hweights] with w hw
              exact sub_nonneg.mpr (hRmono M A x w hw)
            have hfirst : ∀ (S : Finset (Finset α)), S.Nonempty → Inter.firstOf S ∈ S := by
              intro S hn
              unfold Inter.firstOf
              rw [dif_pos hn]
              have hm := Finset.min'_mem (S.image (Fintype.equivFin (Finset α))) (hn.image _)
              obtain ⟨R, hR, he⟩ := Finset.mem_image.mp hm
              simpa only [← he, Equiv.symm_apply_apply] using hR
            have hargmax : ∀ (P : Finset α → Prop) (f : Finset α → ℝ),
                (∃ R, P R) → P (Inter.argmaxOn P f) ∧
                  ∀ R, P R → f R ≤ f (Inter.argmaxOn P f) := by
              intro P f hex
              let K := Finset.univ.filter P
              have hn : K.Nonempty := by
                obtain ⟨R, hR⟩ := hex
                exact ⟨R, by simp [K, hR]⟩
              obtain ⟨R, hR, hmax⟩ := Finset.exists_max_image K f hn
              let S := Finset.univ.filter (fun R => P R ∧ ∀ Q, P Q → f Q ≤ f R)
              have hSn : S.Nonempty := by
                refine ⟨R, ?_⟩
                simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
                exact ⟨(Finset.mem_filter.mp hR).2, fun Q hQ => hmax Q (by simp [K, hQ])⟩
              have hm := hfirst S hSn
              exact (Finset.mem_filter.mp hm).2
            have hargmax_empty : ∀ (P : Finset α → Prop) (f : Finset α → ℝ),
                (¬ ∃ R, P R) → Inter.argmaxOn P f = ∅ := by
              intro P f hn
              have hP : ∀ R, ¬ P R := by simpa using hn
              simp [Inter.argmaxOn, Inter.firstOf, hP]
            have hIB : ∀ (p : ℕ) (M : Fin p → Matroid α) (w : α → ℝ), Inter.IsIndep M (Inter.B M w) := by
              intro p M w
              exact (hargmax (Inter.IsIndep M) (Single.wt w) ⟨∅, fun j => by simp⟩).1
            have hRjmono : ∀ (p : ℕ) (M : Fin p → Matroid α) (j : Fin p)
                (A : Finset α) (x : α) (w : α → ℝ),
                (∀ y, 0 ≤ w y) → Single.wt w (Inter.Rj M j (insert x A) w) ≤ Single.wt w (Inter.Rj M j A w) := by
              intro p M j A x w hw
              let B := Inter.B M w
              let P : Finset α → Finset α → Prop := fun S R => R ⊆ B \ S ∧
                (M j).Indep (↑(S ∪ R) : Set α) ∧ (↑B : Set α) ⊆ (M j).closure (↑(S ∪ R) : Set α)
              by_cases hex : ∃ R, P (insert x A) R
              · let R' := Inter.Rj M j (insert x A) w
                have hs : P (insert x A) R' := (hargmax (P (insert x A)) (Single.wt w) hex).1
                have hind : (M j).Indep (↑(A ∪ R') : Set α) := hs.2.1.subset (by
                  intro y hy
                  simp only [Finset.mem_coe, Finset.mem_union, Finset.mem_insert] at hy ⊢
                  exact hy.elim (fun h => Or.inl (Or.inr h)) Or.inr)
                have hIX : (↑(A ∪ R') : Set α) ⊆ (↑(A ∪ B) : Set α) := by
                  intro y hy
                  rcases Finset.mem_union.mp hy with hyA | hyR
                  · exact Finset.mem_union_left _ hyA
                  · exact Finset.mem_union_right _ (Finset.mem_sdiff.mp (hs.1 hyR)).1
                have hXG : (↑(A ∪ B) : Set α) ⊆ (M j).E := by
                  intro y hy
                  rcases Finset.mem_union.mp hy with hyA | hyB
                  · exact hind.subset_ground (Finset.mem_union_left _ hyA)
                  · exact (hIB p M w j).subset_ground hyB
                obtain ⟨C, hC, hIC⟩ := hind.subset_isBasis_of_subset hIX hXG
                let Cfin := C.toFinset
                have hCfin : (↑Cfin : Set α) = C := by simp [Cfin]
                have hAC : A ⊆ Cfin := by
                  intro y hy
                  have hh := hIC (show y ∈ (↑(A ∪ R') : Set α) by simp [hy])
                  simpa [Cfin] using hh
                have hR'C : R' ⊆ Cfin := by
                  intro y hy
                  have hh := hIC (show y ∈ (↑(A ∪ R') : Set α) by simp [hy])
                  simpa [Cfin] using hh
                have heq : A ∪ (Cfin \ A) = Cfin := by
                  ext y
                  simp only [Finset.mem_union, Finset.mem_sdiff]
                  constructor
                  · intro h
                    exact h.elim (fun hy => hAC hy) And.left
                  · intro hy
                    by_cases hya : y ∈ A
                    · exact Or.inl hya
                    · exact Or.inr ⟨hy, hya⟩
                have hCand : P A (Cfin \ A) := by
                  refine ⟨?_, ?_, ?_⟩
                  · intro y hy
                    rcases Finset.mem_sdiff.mp hy with ⟨hyC, hyA⟩
                    have hyCs : y ∈ C := by simpa [Cfin] using hyC
                    rcases Finset.mem_union.mp (hC.subset hyCs) with hyA' | hyB
                    · exact (hyA hyA').elim
                    · exact Finset.mem_sdiff.mpr ⟨hyB, hyA⟩
                  · rw [heq, hCfin]
                    exact hC.indep
                  · rw [heq, hCfin]
                    exact fun y hy => hC.subset_closure (Finset.mem_union_right _ hy)
                have hRinc : R' ⊆ Cfin \ A := by
                  intro y hy
                  refine Finset.mem_sdiff.mpr ⟨hR'C hy, ?_⟩
                  exact fun hyA => (Finset.mem_sdiff.mp (hs.1 hy)).2 (Finset.mem_insert_of_mem hyA)
                have hwle : Single.wt w R' ≤ Single.wt w (Cfin \ A) :=
                  Finset.sum_le_sum_of_subset_of_nonneg hRinc (fun y hy hny => hw y)
                exact hwle.trans ((hargmax (P A) (Single.wt w) ⟨Cfin \ A, hCand⟩).2 _ hCand)
              · have he : Inter.Rj M j (insert x A) w = ∅ := hargmax_empty (P (insert x A)) (Single.wt w) hex
                rw [he]
                exact Finset.sum_nonneg (fun y hy => hw y)
            have hTsum_nonneg : ∀ (p : ℕ) (M : Fin p → Matroid α) (hp : 0 < p) (A : Finset α) (x : α),
                0 ≤ Inter.Tsum M (fun x => (D x).wLaw) (2 * p) A x := by
              intro p M hp A x
              apply Finset.sum_nonneg
              intro j hj
              apply mul_nonneg (by positivity : (0 : ℝ) ≤ 1 / (2 * (p : ℝ)))
              apply integral_nonneg_of_ae
              filter_upwards [hweights] with w hw
              exact sub_nonneg.mpr (hRjmono p M j A x w hw)
            have hpay_nonneg : ∀ (feas : Finset α → Prop) (T : Finset α → α → ℝ),
                (∀ A x, 0 ≤ T A x) → ∀ v i, 0 ≤ (mechM D feas T owner).pay v i := by
              intro feas T hT v i
              cases hc : bidderChoice D feas T owner (mStage D feas T owner v i) i v with
              | none => simp [mechM, hc]
              | some x =>
                have hx := hchoice feas T _ _ v x hc
                have hf := (hprice feas T _ x (v x) hx.2.1).1
                have hin : (0 : WithTop ℝ) ≤ price D feas T (mStage D feas T owner v i) x := by
                  rw [price, if_pos hf]
                  exact (WithTop.coe_le_coe.mpr (hT _ x)).trans (hinv_lower x _)
                have hfinite : price D feas T (mStage D feas T owner v i) x ≠ ⊤ :=
                  ne_top_of_le_ne_top WithTop.coe_ne_top hx.2.1
                obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp hfinite
                have hrpos : 0 ≤ r := by
                    rw [← hr] at hin
                    exact WithTop.coe_le_coe.mp hin
                simpa [mechM, hc, ← hr, charge] using hrpos
            have hrev_nonneg : ∀ (feas : Finset α → Prop) (T : Finset α → α → ℝ),
                (∀ A x, 0 ≤ T A x) → 0 ≤ (mechM D feas T owner).revenue D := by
              intro feas T hT
              apply integral_nonneg
              intro v
              exact Finset.sum_nonneg (fun i hi => hpay_nonneg feas T hT v i)
            have hsingle_alloc : ∀ (feas : Finset α → Prop), IsUnitDemand feas owner →
                ∀ (A : BMech α n), IsTruthfulIR D feas owner A → ∀ v ∈ typeSpace D,
                ∀ i x, x ∈ A.alloc v → owner x = i → (A.alloc v).filter (fun y => owner y = i) = {x} := by
              intro feas hUD A hA v hv i x hx hox
              have hxm : x ∈ (A.alloc v).filter (fun y => owner y = i) := Finset.mem_filter.mpr ⟨hx, hox⟩
              exact Finset.eq_singleton_iff_unique_mem.mpr ⟨hxm,
                fun y hy => Finset.card_le_one.mp (hUD _ (hA.feasible v hv) i) y hy x hxm⟩
            have hmenu_payment : ∀ (feas : Finset α → Prop), IsUnitDemand feas owner →
                ∀ (A : BMech α n), IsTruthfulIR D feas owner A →
                ∀ v ∈ typeSpace D, ∀ b ∈ typeSpace D, ∀ i x, owner x = i →
                (∀ y, owner y ≠ i → b y = v y) → x ∈ A.alloc v → x ∈ A.alloc b → A.pay v i = A.pay b i := by
              intro feas hUD A hA v hv b hb i x hox he hxv hxb
              have hvf := hsingle_alloc feas hUD A hA v hv i x hxv hox
              have hbf := hsingle_alloc feas hUD A hA b hb i x hxb hox
              have h1 := hA.dsic v hv i b hb he
              have h2 := hA.dsic b hb i v hv (fun y hy => (he y hy).symm)
              simp only [BMech.utility, BMech.valueOf, hvf, hbf, Finset.sum_singleton] at h1 h2
              linarith
            have hcoordinate_mono : ∀ (feas : Finset α → Prop), IsUnitDemand feas owner →
                ∀ (A : BMech α n), IsTruthfulIR D feas owner A →
                ∀ v ∈ typeSpace D, ∀ b ∈ typeSpace D, ∀ x,
                (∀ y, y ≠ x → b y = v y) → v x < b x → x ∈ A.alloc v → x ∈ A.alloc b := by
              intro feas hUD A hA v hv b hb x he hlt hxv
              by_contra hxb
              let i := owner x
              have heo : ∀ y, owner y ≠ i → b y = v y := by
                intro y hy
                apply he y
                intro hyx
                subst y
                exact hy rfl
              have h1 := hA.dsic v hv i b hb heo
              have h2 := hA.dsic b hb i v hv (fun y hy => (heo y hy).symm)
              have hvf := hsingle_alloc feas hUD A hA v hv i x hxv rfl
              have hvv : A.valueOf owner i v v = v x := by simp [BMech.valueOf, hvf]
              have hbv : A.valueOf owner i b v = b x := by simp [BMech.valueOf, hvf]
              have hvals : A.valueOf owner i v b = A.valueOf owner i b b := by
                unfold BMech.valueOf
                apply Finset.sum_congr rfl
                intro y hy
                have hne : y ≠ x := by
                  intro hyx
                  subst y
                  exact hxb (Finset.mem_filter.mp hy).1
                exact (he y hne).symm
              unfold BMech.utility at h1 h2
              rw [hvv, hvals] at h1
              rw [hbv] at h2
              linarith
            have hclip_coord_prior_int : ∀ x, Integrable (fun v : α → ℝ => max ((D x).phi (v x)) 0) (prior D) := by
              intro x
              exact (measurePreserving_eval (fun x => (D x).law) x).integrable_comp_of_integrable (hclip_int x)
            have halloc_clip_int : ∀ (A : BMech α n), (∀ x, MeasurableSet {v | x ∈ A.alloc v}) →
                Integrable (fun v => ∑ x ∈ A.alloc v, max ((D x).phi (v x)) 0) (prior D) := by
              intro A hmeas
              have hh : Integrable (fun v => ∑ x : α, if x ∈ A.alloc v then max ((D x).phi (v x)) 0 else 0) (prior D) := by
                apply integrable_finsetSum
                intro x hx
                convert (hclip_coord_prior_int x).indicator (hmeas x) using 1 <;> first | rfl | (funext v; simp [Set.indicator_apply])
              convert hh using 1
              funext v
              have heq : Finset.univ.filter (fun x => x ∈ A.alloc v) = A.alloc v := by
                ext x
                simp
              rw [← Finset.sum_filter, heq]
            have hsingle_alloc_virtual_le : ∀ (M : Matroid α) (A : BMech α n),
                IsTruthfulIR D (fun S => M.Indep (↑S : Set α)) owner A →
                (∫ v, ∑ x ∈ A.alloc v, max ((D x).phi (v x)) 0 ∂prior D) ≤
                  ∫ v, Single.optW M (fun x => (D x).phi (v x)) ∂prior D := by
              intro M A hA
              apply integral_mono_ae (halloc_clip_int A hA.alloc_measurable) (hvirtual_opt_int M)
              filter_upwards [hprior_support] with v hv
              rw [hsingle_clip_opt M]
              exact Finset.le_sup' (Single.wt (fun x => max ((D x).phi (v x)) 0))
                (by simp [Single.indepSets, hA.feasible v hv])
            have hinter_alloc_virtual_le : ∀ (p : ℕ) (M : Fin p → Matroid α) (A : BMech α n),
                IsTruthfulIR D (Inter.IsIndep M) owner A →
                (∫ v, ∑ x ∈ A.alloc v, max ((D x).phi (v x)) 0 ∂prior D) ≤
                  ∫ v, Inter.OPT M (fun x => (D x).phi (v x)) ∂prior D := by
              intro p M A hA
              apply integral_mono_ae (halloc_clip_int A hA.alloc_measurable) (hinter_virtual_opt_int p M)
              filter_upwards [hprior_support] with v hv
              rw [hinter_clip_opt p M]
              exact Finset.le_sup' (Single.wt (fun x => max ((D x).phi (v x)) 0))
                (by simp [hA.feasible v hv])
            have hresample : ∀ x : α,
                MeasurePreserving (fun q : (α → ℝ) × ℝ => Function.update q.1 x q.2)
                  ((prior D).prod (D x).law) (prior D) := by
              intro x
              have hm : Measurable (fun q : (α → ℝ) × ℝ => Function.update q.1 x q.2) := by
                apply measurable_pi_lambda
                intro y
                by_cases hy : y = x
                · subst y
                  simpa using measurable_snd
                · simpa only [Function.update_of_ne hy, Function.comp_def] using
                    (measurable_pi_apply y).comp measurable_fst
              refine ⟨hm, (Measure.pi_eq (fun s hs => ?_)).symm⟩
              rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
              have he : (fun q : (α → ℝ) × ℝ => Function.update q.1 x q.2) ⁻¹' Set.univ.pi s =
                  (Set.univ.pi (Function.update s x Set.univ)) ×ˢ s x := by
                ext q
                simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]
                constructor
                · intro h
                  constructor
                  · intro y
                    by_cases hy : y = x
                    · subst y; simp
                    · simpa [Function.update_of_ne hy] using h y
                  · simpa using h x
                · rintro ⟨h, hx⟩ y
                  by_cases hy : y = x
                  · subst y; simpa using hx
                  · simpa [Function.update_of_ne hy] using h y
              rw [he, Measure.prod_prod, prior, Measure.pi_pi]
              have hp : (∏ y, (D y).law ((Function.update s x Set.univ) y)) =
                  ∏ y ∈ Finset.univ.erase x, (D y).law (s y) := by
                rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ x)]
                simp only [Function.update_self, measure_univ, mul_one]
                apply Finset.prod_congr rfl
                intro y hy
                rw [Function.update_of_ne (Finset.ne_of_mem_erase hy)]
              rw [hp, Finset.prod_erase_mul _ _ (Finset.mem_univ x)]
            have hresample_integral : ∀ (x : α) (f : (α → ℝ) → ℝ), Integrable f (prior D) →
                (∫ v, f v ∂prior D) = ∫ v, ∫ r, f (Function.update v x r) ∂(D x).law ∂prior D := by
              intro x f hf
              have hfi := (hresample x).integrable_comp_of_integrable hf
              have he : (∫ q, f (Function.update q.1 x q.2) ∂((prior D).prod (D x).law)) =
                  ∫ v, f v ∂prior D := by
                have hm : AEStronglyMeasurable f (Measure.map
                    (fun q : (α → ℝ) × ℝ => Function.update q.1 x q.2) ((prior D).prod (D x).law)) := by
                  rw [(hresample x).map_eq]
                  exact hf.aestronglyMeasurable
                have hh := integral_map (hresample x).measurable.aemeasurable hm
                rw [(hresample x).map_eq] at hh
                exact hh.symm
              exact he.symm.trans (integral_prod _ hfi)
            have hslice_bound : ∀ (feas : Finset α → Prop), IsUnitDemand feas owner →
                ∀ (A : BMech α n), IsTruthfulIR D feas owner A → ∀ v ∈ typeSpace D, ∀ x,
                (∫ r, if x ∈ A.alloc (Function.update v x r) then A.pay (Function.update v x r) (owner x)
                  else 0 ∂(D x).law) ≤
                ∫ r, if x ∈ A.alloc (Function.update v x r) then max ((D x).phi r) 0
                  else 0 ∂(D x).law := by
              intro feas hUD A hA v hv x
              let K := {r : ℝ | r ∈ (D x).I ∧ x ∈ A.alloc (Function.update v x r)}
              have htype : ∀ r ∈ (D x).I, Function.update v x r ∈ typeSpace D := by
                intro r hr y
                by_cases hy : y = x
                · subst y; simpa using hr
                · simpa [Function.update_of_ne hy] using hv y
              by_cases hne : K.Nonempty
              · obtain ⟨a, ha⟩ := hne
                have hne : K.Nonempty := ⟨a, ha⟩
                let u := Function.update v x a
                have hu : u ∈ typeSpace D := htype a ha.1
                have hxu : x ∈ A.alloc u := ha.2
                let P := A.pay u (owner x)
                have hpay : ∀ r ∈ K, A.pay (Function.update v x r) (owner x) = P := by
                  intro r hr
                  apply hmenu_payment feas hUD A hA _ (htype r hr.1) u hu (owner x) x rfl
                  · intro y hy
                    have hyx : y ≠ x := by intro h; subst y; exact hy rfl
                    simp [u, Function.update_of_ne hyx]
                  · exact hr.2
                  · exact hxu
                have hlower : ∀ r ∈ K, P ≤ r := by
                  intro r hr
                  have hp := hA.ir_served _ (htype r hr.1) (owner x) x hr.2 rfl
                  rw [hpay r hr] at hp
                  simpa using hp
                have hbd : BddBelow K := ⟨P, hlower⟩
                let c := sInf K
                have hPc : P ≤ c := le_csInf hne hlower
                have hcut : ∀ r ∈ (D x).I, c < r → x ∈ A.alloc (Function.update v x r) := by
                  intro r hr hcr
                  obtain ⟨s, hs, hsr⟩ := exists_lt_of_csInf_lt hne hcr
                  apply hcoordinate_mono feas hUD A hA _ (htype s hs.1) _ (htype r hr) x
                    (fun y hy => by simp [Function.update_of_ne hy]) (by simpa using hsr) hs.2
                haveI := hnoatoms x
                have hevent : ∀ᵐ r ∂(D x).law,
                    (x ∈ A.alloc (Function.update v x r) ↔ c < r) := by
                  filter_upwards [hsupport x, (D x).law.ae_ne c] with r hr hrc
                  constructor
                  · intro hx
                    exact lt_of_le_of_ne (csInf_le hbd ⟨hr, hx⟩) (Ne.symm hrc)
                  · exact hcut r hr
                have hleft : (∫ r, if x ∈ A.alloc (Function.update v x r) then
                    A.pay (Function.update v x r) (owner x) else 0 ∂(D x).law) =
                    P * (1 - (D x).cdf c) := by
                  have hh := integral_indicator_const (μ := (D x).law) (s := Set.Ioi c) P measurableSet_Ioi
                  rw [htail_cdf] at hh
                  rw [mul_comm]
                  refine (integral_congr_ae ?_).trans hh
                  filter_upwards [hsupport x, hevent] with r hr he
                  by_cases hx : x ∈ A.alloc (Function.update v x r)
                  · convert hpay r ⟨hr, hx⟩ using 1 <;> simp [hx, Set.indicator, he.mp hx]
                  · simp [hx, Set.indicator_of_notMem (show r ∉ Set.Ioi c from fun h => hx (he.mpr h))]
                have hright : (∫ r, if x ∈ A.alloc (Function.update v x r) then max ((D x).phi r) 0
                    else 0 ∂(D x).law) = ∫ r in Set.Ioi c, max ((D x).phi r) 0 ∂(D x).law := by
                  rw [← integral_indicator measurableSet_Ioi]
                  apply integral_congr_ae
                  filter_upwards [hevent] with r he
                  simp only [Set.indicator, Set.mem_Ioi, ← he]
                rw [hleft, hright]
                exact (mul_le_mul_of_nonneg_right hPc (sub_nonneg.mpr (hcdf x c).2)).trans
                  (hposted_virtual_bound x c)
              · have hnot : ∀ r ∈ (D x).I, x ∉ A.alloc (Function.update v x r) := by
                  intro r hr hx
                  exact hne ⟨r, hr, hx⟩
                have hl : (fun r => if x ∈ A.alloc (Function.update v x r) then
                    A.pay (Function.update v x r) (owner x) else 0) =ᵐ[(D x).law] 0 := by
                  filter_upwards [hsupport x] with r hr
                  simp [hnot r hr]
                have hr : (fun r => if x ∈ A.alloc (Function.update v x r) then
                    max ((D x).phi r) 0 else 0) =ᵐ[(D x).law] 0 := by
                  filter_upwards [hsupport x] with r hr
                  simp [hnot r hr]
                rw [integral_congr_ae hl, integral_congr_ae hr]
            have hbenchmark_virtual : ∀ (feas : Finset α → Prop), IsUnitDemand feas owner →
                ∀ (A : BMech α n), IsTruthfulIR D feas owner A →
                A.revenue D ≤ ∫ v, ∑ x ∈ A.alloc v, max ((D x).phi (v x)) 0 ∂prior D := by
              intro feas hUD A hA
              let f : α → (α → ℝ) → ℝ := fun x v => if x ∈ A.alloc v then A.pay v (owner x) else 0
              let q : α → (α → ℝ) → ℝ := fun x v => if x ∈ A.alloc v then max ((D x).phi (v x)) 0 else 0
              have hf : ∀ x, Integrable (f x) (prior D) := by
                intro x
                convert (hA.pay_integrable (owner x)).indicator (hA.alloc_measurable x) using 1 <;> first | rfl | (funext v; simp [f, Set.indicator_apply])
              have hq : ∀ x, Integrable (q x) (prior D) := by
                intro x
                convert (hclip_coord_prior_int x).indicator (hA.alloc_measurable x) using 1 <;> first | rfl | (funext v; simp [q, Set.indicator_apply])
              have he : ∀ v ∈ typeSpace D, (∑ i, A.pay v i) = ∑ x, f x v := by
                intro v hv
                rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ) (g := owner)
                  (fun x _ => Finset.mem_univ (owner x))]
                apply Finset.sum_congr rfl
                intro i hi
                have heq : (∑ x ∈ Finset.univ.filter (fun x => owner x = i), f x v) =
                    ∑ x ∈ (A.alloc v).filter (fun x => owner x = i), A.pay v i := by
                  simp only [f]
                  rw [← Finset.sum_filter]
                  apply Finset.sum_congr
                  · ext x
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                    exact and_comm
                  · intro x hx
                    rw [(Finset.mem_filter.mp hx).2]
                rw [heq, Finset.sum_const, nsmul_eq_mul]
                by_cases hn : ((A.alloc v).filter (fun x => owner x = i)).Nonempty
                · have hc : ((A.alloc v).filter (fun x => owner x = i)).card = 1 :=
                    Nat.le_antisymm (hUD _ (hA.feasible v hv) i) hn.card_pos
                  simp [hc]
                · rw [Finset.not_nonempty_iff_eq_empty.mp hn, hA.ir_unserved v hv i
                    (Finset.not_nonempty_iff_eq_empty.mp hn)]
                  simp
              have hrev : A.revenue D = ∑ x, ∫ v, f x v ∂prior D := by
                rw [BMech.revenue, ← integral_finsetSum _ (fun x _ => hf x)]
                apply integral_congr_ae
                filter_upwards [hprior_support] with v hv
                exact he v hv
              have hvirt : (∫ v, ∑ x ∈ A.alloc v, max ((D x).phi (v x)) 0 ∂prior D) =
                  ∑ x, ∫ v, q x v ∂prior D := by
                rw [← integral_finsetSum _ (fun x _ => hq x)]
                apply integral_congr_ae
                apply Filter.Eventually.of_forall
                intro v
                simp only [q]
                rw [← Finset.sum_filter]
                congr 1
                ext x
                simp
              rw [hrev, hvirt]
              apply Finset.sum_le_sum
              intro x hx
              rw [hresample_integral x _ (hf x), hresample_integral x _ (hq x)]
              apply integral_mono_ae ((hresample x).integrable_comp_of_integrable (hf x)).integral_prod_left
                ((hresample x).integrable_comp_of_integrable (hq x)).integral_prod_left
              filter_upwards [hprior_support] with v hv
              simpa only [f, q, Function.update_self, Function.comp_def, Prod.fst, Prod.snd] using hslice_bound feas hUD A hA v hv x

            have hsort_mem : ∀ (i : Fin n) (key : α → WithTop ℝ) (x : α),
                x ∈ sortGroup owner i key ↔ owner x = i := by
              intro i key x
              simp [sortGroup, List.mem_insertionSort]
            have hfind_props : ∀ (L : List α) (P : α → Bool) (x : α),
                L.find? P = some x → x ∈ L ∧ P x = true := by
              intro L P x
              induction L with
              | nil => simp
              | cons y L ih =>
                intro hx
                by_cases hy : P y = true
                · have hxy : y = x := by simpa [hy] using hx
                  subst y
                  exact ⟨by simp, hy⟩
                · have hh : L.find? P = some x := by simpa [hy] using hx
                  exact ⟨List.mem_cons_of_mem y (ih hh).1, (ih hh).2⟩
            have hfind_switch : ∀ (L : List α) (P Q : α → Bool) (x : α),
                L.find? P = some x → Q x = true →
                (∀ y, y ≠ x → P y = Q y) → L.find? Q = some x := by
              intro L P Q x
              induction L with
              | nil => simp
              | cons y L ih =>
                intro hp hqx he
                by_cases hpy : P y = true
                · have hyx : y = x := by simpa [hpy] using hp
                  subst y
                  simp [hqx]
                · have hpl : L.find? P = some x := by simpa [hpy] using hp
                  by_cases hqy : Q y = true
                  · have hyx : y = x := by
                      by_contra hne
                      exact hpy ((he y hne).trans hqy)
                    subst y
                    simp [hqx]
                  · simpa [hqy] using ih hpl hqx he
            have hcopies_choice : ∀ (feas : Finset α → Prop) (T : Finset α → α → ℝ)
                (A : Finset α) (i : Fin n) (b : α → ℝ) (x : α),
                copiesChoice D feas T owner A i b = some x →
                owner x = i ∧ price D feas T A x ≤ (b x : WithTop ℝ) := by
              intro feas T A i b x hx
              have hh := hfind_props _ _ x hx
              exact ⟨(hsort_mem i _ x).mp hh.1, of_decide_eq_true hh.2⟩
            have hcopies_choice_congr : ∀ (feas : Finset α → Prop) (T : Finset α → α → ℝ)
                (A : Finset α) (i : Fin n) (b v : α → ℝ),
                (∀ x, owner x = i → b x = v x) →
                copiesChoice D feas T owner A i b = copiesChoice D feas T owner A i v := by
              intro feas T A i b v he
              unfold copiesChoice
              apply List.find?_congr
              intro x hx
              rw [he x ((hsort_mem i _ x).mp hx)]
            have hcopies_stage_congr : ∀ (feas : Finset α → Prop) (T : Finset α → α → ℝ)
                (i : Fin n) (b v : α → ℝ),
                (∀ x, owner x ≠ i → b x = v x) →
                ∀ k ≤ (i : ℕ), copiesStage D feas T owner b k = copiesStage D feas T owner v k := by
              intro feas T i b v he k
              induction k with
              | zero => simp [copiesStage]
              | succ k ih =>
                intro hk
                have hki : k < (i : ℕ) := by omega
                have hkn : k < n := lt_trans hki i.isLt
                have hc := hcopies_choice_congr feas T (copiesStage D feas T owner v k) ⟨k, hkn⟩ b v
                  (fun x hx => he x (by
                    intro hh
                    have hhval := congrArg Fin.val (hx.symm.trans hh)
                    change k = (i : ℕ) at hhval
                    omega))
                simp only [copiesStage, dif_pos hkn, ih (by omega), hc]
            have hcopies_stage_filter : ∀ (feas : Finset α → Prop) (T : Finset α → α → ℝ)
                (b : α → ℝ) (i : Fin n) (k : ℕ),
                (copiesStage D feas T owner b k).filter (fun x => owner x = i) =
                  if (i : ℕ) < k then
                    (copiesChoice D feas T owner (copiesStage D feas T owner b i) i b).toFinset
                  else ∅ := by
              intro feas T b i k
              induction k with
              | zero => simp [copiesStage]
              | succ k ih =>
                by_cases hkn : k < n
                · by_cases hki : k = (i : ℕ)
                  · subst k
                    have hprev : (copiesStage D feas T owner b i).filter (fun x => owner x = i) = ∅ := by
                      rw [ih]
                      simp
                    rw [copiesStage, dif_pos i.isLt]
                    have hei : (⟨(i : ℕ), i.isLt⟩ : Fin n) = i := Fin.eta i i.isLt
                    rw [hei]
                    cases hc : copiesChoice D feas T owner (copiesStage D feas T owner b i) i b with
                    | none => simp [hprev]
                    | some x =>
                      have hox := (hcopies_choice feas T _ i b x hc).1
                      simp [Finset.filter_insert, hox, hprev]
                  · have hlt : ((i : ℕ) < k + 1) = ((i : ℕ) < k) := by apply propext; omega
                    rw [copiesStage, dif_pos hkn]
                    cases hc : copiesChoice D feas T owner (copiesStage D feas T owner b k) ⟨k, hkn⟩ b with
                    | none => simpa only [hlt] using ih
                    | some x =>
                      have hox : owner x ≠ i := by
                        intro he
                        have hh := congrArg Fin.val ((hcopies_choice feas T _ _ b x hc).1.symm.trans he)
                        change k = (i : ℕ) at hh
                        exact hki hh
                      simpa only [Finset.filter_insert, hox, if_false, hlt] using ih
                · have hik : (i : ℕ) < k := lt_of_lt_of_le i.isLt (Nat.le_of_not_gt hkn)
                  simpa [copiesStage, hkn, hik, Nat.lt_succ_of_lt hik] using ih
            have hcopies_stage_update : ∀ (feas : Finset α → Prop) (T : Finset α → α → ℝ)
                (x : α) (v : α → ℝ) (r : ℝ),
                copiesStage D feas T owner (Function.update v x r) (owner x) =
                  copiesStage D feas T owner v (owner x) := by
              intro feas T x v r
              apply hcopies_stage_congr feas T (owner x) _ _ _ _ le_rfl
              intro y hy
              apply Function.update_of_ne
              intro hyx
              subst y
              exact hy rfl

            have hcopies_fixed_switch : ∀ (feas : Finset α → Prop) (T : Finset α → α → ℝ)
                (A : Finset α) (i : Fin n) (v : α → ℝ) (x : α) (a r : ℝ),
                copiesChoice D feas T owner A i (Function.update v x a) = some x →
                price D feas T A x ≤ (r : WithTop ℝ) →
                copiesChoice D feas T owner A i (Function.update v x r) = some x := by
              intro feas T A i v x a r ha hr
              apply hfind_switch _ _ _ x ha (by simpa using hr)
              intro y hy
              simp only [Function.update_of_ne hy]
            have hcopies_slice_eq : ∀ (feas : Finset α → Prop) (T : Finset α → α → ℝ),
                (∀ A x, 0 ≤ T A x) → ∀ (v : α → ℝ) (x : α),
                (∫ r, if copiesChoice D feas T owner
                    (copiesStage D feas T owner (Function.update v x r) (owner x)) (owner x)
                    (Function.update v x r) = some x then
                  charge (price D feas T (copiesStage D feas T owner (Function.update v x r) (owner x)) x)
                  else 0 ∂(D x).law) =
                ∫ r, if copiesChoice D feas T owner
                    (copiesStage D feas T owner (Function.update v x r) (owner x)) (owner x)
                    (Function.update v x r) = some x then max ((D x).phi r) 0 else 0 ∂(D x).law := by
              intro feas T hT v x
              simp only [hcopies_stage_update]
              let S := copiesStage D feas T owner v (owner x)
              change (∫ r, if copiesChoice D feas T owner S (owner x) (Function.update v x r) = some x then
                charge (price D feas T S x) else 0 ∂(D x).law) =
                ∫ r, if copiesChoice D feas T owner S (owner x) (Function.update v x r) = some x then
                  max ((D x).phi r) 0 else 0 ∂(D x).law
              by_cases hex : ∃ a : ℝ, copiesChoice D feas T owner S (owner x) (Function.update v x a) = some x
              · obtain ⟨a, ha⟩ := hex
                have hf : feas (insert x S) := (hprice feas T S x a
                  (by simpa using (hcopies_choice feas T S (owner x) _ x ha).2)).1
                have hiff : ∀ r, copiesChoice D feas T owner S (owner x) (Function.update v x r) = some x ↔
                    price D feas T S x ≤ (r : WithTop ℝ) := by
                  intro r
                  constructor
                  · intro hr
                    simpa using (hcopies_choice feas T S (owner x) _ x hr).2
                  · exact hcopies_fixed_switch feas T S (owner x) v x a r ha
                simp only [hiff, price, if_pos hf]
                exact (hreserve_virtual x (T S x) (hT S x)).symm
              · have hn : ∀ r : ℝ, copiesChoice D feas T owner S (owner x) (Function.update v x r) ≠ some x :=
                  fun r hr => hex ⟨r, hr⟩
                simp only [hn, if_false]
            have hprice_event_meas : ∀ (feas : Finset α → Prop) (T : Finset α → α → ℝ)
                (A : Finset α) (x : α), Measurable (fun b : α → ℝ => price D feas T A x ≤ (b x : WithTop ℝ)) := by
              intro feas T A x
              by_cases htop : price D feas T A x = ⊤
              · simp [htop]
              · obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp htop
                simp only [← hr, WithTop.coe_le_coe]
                exact measurable_le.comp (measurable_const.prodMk (measurable_pi_apply x))
            have hcopies_choice_meas : ∀ (feas : Finset α → Prop) (T : Finset α → α → ℝ)
                (A : Finset α) (i : Fin n), Measurable (copiesChoice D feas T owner A i) := by
              intro feas T A i
              unfold copiesChoice
              generalize advGroupOrder D feas T owner A i = L
              induction L with
              | nil => exact measurable_const
              | cons x L ih =>
                have he : (fun b : α → ℝ => (x :: L).find?
                    (fun y => decide (price D feas T A y ≤ (b y : WithTop ℝ)))) =
                    fun b => if price D feas T A x ≤ (b x : WithTop ℝ) then some x else
                      L.find? (fun y => decide (price D feas T A y ≤ (b y : WithTop ℝ))) := by
                  funext b
                  by_cases hb : price D feas T A x ≤ (b x : WithTop ℝ) <;> simp [hb]
                rw [he]
                exact Measurable.ite (measurableSet_setOf.mpr (hprice_event_meas feas T A x)) measurable_const ih
            have hcopies_stage_meas : ∀ (feas : Finset α → Prop) (T : Finset α → α → ℝ) (k : ℕ),
                Measurable (fun b => copiesStage D feas T owner b k) := by
              intro feas T k
              induction k with
              | zero => exact measurable_const
              | succ k ih =>
                by_cases hk : k < n
                · have hj : Measurable (fun q : Finset α × (α → ℝ) =>
                      copiesChoice D feas T owner q.1 ⟨k, hk⟩ q.2) :=
                    measurable_from_prod_countable_right (fun A => hcopies_choice_meas feas T A ⟨k, hk⟩)
                  have hc := hj.comp (ih.prodMk measurable_id)
                  have hm := (measurable_of_countable (fun q : Finset α × Option α =>
                    match q.2 with | none => q.1 | some x => insert x q.1)).comp (ih.prodMk hc)
                  convert hm using 1
                  funext b
                  dsimp only [Function.comp_def, Prod.fst, Prod.snd, id_eq]
                  rw [copiesStage, dif_pos hk]
                  cases copiesChoice D feas T owner (copiesStage D feas T owner b k) ⟨k, hk⟩ b <;> rfl
                · simpa only [copiesStage, dif_neg hk] using ih
            have hcopies_event_meas : ∀ (feas : Finset α → Prop) (T : Finset α → α → ℝ) (x : α),
                MeasurableSet {v | copiesChoice D feas T owner (copiesStage D feas T owner v (owner x))
                  (owner x) v = some x} := by
              intro feas T x
              have hj : Measurable (fun q : Finset α × (α → ℝ) =>
                  copiesChoice D feas T owner q.1 (owner x) q.2) :=
                measurable_from_prod_countable_right (fun A => hcopies_choice_meas feas T A (owner x))
              exact measurableSet_eq_fun (hj.comp ((hcopies_stage_meas feas T (owner x)).prodMk measurable_id))
                measurable_const
            have hcopies_virtual_eq : ∀ (feas : Finset α → Prop) (T : Finset α → α → ℝ),
                (∀ A x, 0 ≤ T A x) → copiesRevenue D feas T owner =
                ∫ v, ∑ x ∈ copiesAlloc D feas T owner v, max ((D x).phi (v x)) 0 ∂prior D := by
              intro feas T hT
              let C : (α → ℝ) → α → Prop := fun v x => copiesChoice D feas T owner
                (copiesStage D feas T owner v (owner x)) (owner x) v = some x
              let f : α → (α → ℝ) → ℝ := fun x v => if C v x then
                charge (price D feas T (copiesStage D feas T owner v (owner x)) x) else 0
              let q : α → (α → ℝ) → ℝ := fun x v => if C v x then max ((D x).phi (v x)) 0 else 0
              have hmem : ∀ v x, x ∈ copiesAlloc D feas T owner v ↔ C v x := by
                intro v x
                have he := congrArg (fun S : Finset α => x ∈ S)
                  (hcopies_stage_filter feas T v (owner x) n)
                simpa [C, copiesAlloc, (owner x).isLt] using Iff.of_eq he
              have hf : ∀ x, Integrable (f x) (prior D) := by
                intro x
                have hm : Measurable (f x) := by
                  apply Measurable.ite (hcopies_event_meas feas T x)
                  · exact (measurable_of_countable (fun A : Finset α => charge (price D feas T A x))).comp
                      (hcopies_stage_meas feas T (owner x))
                  · exact measurable_const
                obtain ⟨B, hB⟩ := (Set.finite_range (fun A : Finset α => ‖charge (price D feas T A x)‖)).bddAbove
                apply Integrable.of_bound hm.aestronglyMeasurable (max B 0)
                apply Filter.Eventually.of_forall
                intro v
                dsimp only [f]
                split_ifs
                · exact (hB (Set.mem_range_self _)).trans (le_max_left _ _)
                · simpa using le_max_right B 0
              have hq : ∀ x, Integrable (q x) (prior D) := by
                intro x
                convert (hclip_coord_prior_int x).indicator (hcopies_event_meas feas T x) using 1 <;>
                  first | rfl | (funext v; simp [q, C, Set.indicator_apply])
              have hpay_sum : ∀ v, copiesPayment D feas T owner v = ∑ x, f x v := by
                intro v
                rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ) (g := owner)
                  (fun x _ => Finset.mem_univ (owner x))]
                apply Finset.sum_congr rfl
                intro i hi
                change (match copiesChoice D feas T owner (copiesStage D feas T owner v i) i v with
                  | some x => charge (price D feas T (copiesStage D feas T owner v i) x)
                  | none => 0) = _
                cases hc : copiesChoice D feas T owner (copiesStage D feas T owner v i) i v with
                | none =>
                  symm
                  apply Finset.sum_eq_zero
                  intro x hx
                  have hox := (Finset.mem_filter.mp hx).2
                  simp [f, C, hox, hc]
                | some x =>
                  have hox := (hcopies_choice feas T _ i v x hc).1
                  rw [Finset.sum_eq_single x]
                  · simp [f, C, hox, hc]
                  · intro y hy hyx
                    have hoy := (Finset.mem_filter.mp hy).2
                    simp [f, C, hoy, hc, Ne.symm hyx]
                  · intro hnot
                    exact (hnot (by simp [hox])).elim
              have hq_sum : ∀ v, (∑ x ∈ copiesAlloc D feas T owner v, max ((D x).phi (v x)) 0) = ∑ x, q x v := by
                intro v
                simp only [q, ← hmem]
                rw [← Finset.sum_filter]
                congr 1
                ext x
                simp
              rw [copiesRevenue]
              simp_rw [hpay_sum, hq_sum]
              rw [integral_finsetSum _ (fun x _ => hf x), integral_finsetSum _ (fun x _ => hq x)]
              apply Finset.sum_congr rfl
              intro x hx
              rw [hresample_integral x _ (hf x), hresample_integral x _ (hq x)]
              apply integral_congr_ae
              apply Filter.Eventually.of_forall
              intro v
              simpa only [f, q, C, Function.update_self] using hcopies_slice_eq feas T hT v x

            have hinv_prior_ae : ∀ (T : Finset α → α → ℝ),
                ∀ᵐ v ∂prior D, ∀ (A : Finset α) (x : α),
                  ((D x).phiInv (T A x) ≤ (v x : WithTop ℝ) ↔ T A x ≤ (D x).phi (v x)) := by
              intro T
              apply Filter.eventually_all.mpr
              intro A
              apply Filter.eventually_all.mpr
              intro x
              exact (measurePreserving_eval (fun x => (D x).law) x).quasiMeasurePreserving.ae (hinv_ae x (T A x))
            have hcopies_selected_nonneg : ∀ (feas : Finset α → Prop) (T : Finset α → α → ℝ),
                (∀ A x, 0 ≤ T A x) → ∀ᵐ v ∂prior D, ∀ x ∈ copiesAlloc D feas T owner v, 0 ≤ (D x).phi (v x) := by
              intro feas T hT
              filter_upwards [hinv_prior_ae T] with v hv
              intro x hx
              have he := congrArg (fun S : Finset α => x ∈ S)
                (hcopies_stage_filter feas T v (owner x) n)
              have hc : copiesChoice D feas T owner (copiesStage D feas T owner v (owner x)) (owner x) v = some x := by
                have hh : x ∈ (copiesChoice D feas T owner (copiesStage D feas T owner v (owner x))
                    (owner x) v).toFinset := by
                  have hh := Iff.of_eq he
                  simpa [(owner x).isLt, copiesAlloc] using hh.mp (by simpa [copiesAlloc] using hx)
                simpa using hh
              have hp := (hcopies_choice feas T _ _ v x hc).2
              have hf := (hprice feas T _ x (v x) hp).1
              rw [price, if_pos hf] at hp
              exact (hT _ x).trans ((hv _ x).mp hp)
            have hcopies_myerson : ∀ (feas : Finset α → Prop) (T : Finset α → α → ℝ),
                (∀ A x, 0 ≤ T A x) → copiesRevenue D feas T owner = copiesVirtualSurplus D feas T owner := by
              intro feas T hT
              rw [hcopies_virtual_eq feas T hT, copiesVirtualSurplus]
              apply integral_congr_ae
              filter_upwards [hcopies_selected_nonneg feas T hT] with v hv
              apply Finset.sum_congr rfl
              intro x hx
              exact max_eq_left (hv x hx)

            have hblock_mp : ∀ i : Fin n,
                MeasurePreserving (fun q : (α → ℝ) × (α → ℝ) => fun x => if owner x = i then q.2 x else q.1 x)
                  ((prior D).prod (prior D)) (prior D) := by
              intro i
              have hm : Measurable (fun q : (α → ℝ) × (α → ℝ) => fun x => if owner x = i then q.2 x else q.1 x) := by
                apply measurable_pi_lambda
                intro x
                by_cases hx : owner x = i
                · simpa only [if_pos hx, Function.comp_def] using (measurable_pi_apply x).comp measurable_snd
                · simpa only [if_neg hx, Function.comp_def] using (measurable_pi_apply x).comp measurable_fst
              refine ⟨hm, (Measure.pi_eq (fun s hs => ?_)).symm⟩
              rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
              have he : (fun q : (α → ℝ) × (α → ℝ) => fun x => if owner x = i then q.2 x else q.1 x) ⁻¹'
                  Set.univ.pi s =
                  (Set.univ.pi fun x => if owner x = i then Set.univ else s x) ×ˢ
                  (Set.univ.pi fun x => if owner x = i then s x else Set.univ) := by
                ext q
                simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]
                constructor
                · intro h
                  constructor
                  · intro x
                    by_cases hx : owner x = i
                    · simp only [if_pos hx, Set.mem_univ]
                    · simpa only [if_neg hx] using h x
                  · intro x
                    by_cases hx : owner x = i
                    · simpa only [if_pos hx] using h x
                    · simp only [if_neg hx, Set.mem_univ]
                · rintro ⟨h₁, h₂⟩ x
                  by_cases hx : owner x = i
                  · simpa only [if_pos hx] using h₂ x
                  · simpa only [if_neg hx] using h₁ x
              rw [he, Measure.prod_prod, prior, Measure.pi_pi, Measure.pi_pi, ← Finset.prod_mul_distrib]
              apply Finset.prod_congr rfl
              intro x hx
              by_cases hox : owner x = i <;> simp [hox]
            have hfinite_state_int : ∀ (f : Finset α × Option α → ℝ)
                (g : (α → ℝ) → Finset α × Option α), Measurable g → Integrable (fun v => f (g v)) (prior D) := by
              intro f g hg
              obtain ⟨B, hB⟩ := (Set.finite_range (fun q => ‖f q‖)).bddAbove
              apply Integrable.of_bound ((measurable_of_countable f).comp hg).aestronglyMeasurable B
              exact Filter.Eventually.of_forall (fun v => hB (Set.mem_range_self (g v)))
            have hgroup_transition : ∀ (i : Fin n) (G : (α → ℝ) → Finset α)
                (P : Finset α → (α → ℝ) → Option α),
                Measurable G → (∀ S, Measurable (P S)) →
                (∀ a b, (∀ x, owner x ≠ i → a x = b x) → G a = G b) →
                (∀ S a b, (∀ x, owner x = i → a x = b x) → P S a = P S b) →
                ∀ f : Finset α × Option α → ℝ,
                (∫ v, f (G v, P (G v) v) ∂prior D) =
                  ∫ v, ∫ b, f (G v, P (G v) b) ∂prior D ∂prior D := by
              intro i G P hG hP hGs hPs f
              have hPM : Measurable (fun q : Finset α × (α → ℝ) => P q.1 q.2) :=
                measurable_from_prod_countable_right hP
              have hF : Integrable (fun v => f (G v, P (G v) v)) (prior D) :=
                hfinite_state_int f _ (hG.prodMk (hPM.comp (hG.prodMk measurable_id)))
              have hFI := (hblock_mp i).integrable_comp_of_integrable hF
              simp only [Function.comp_def] at hFI
              have hm : AEStronglyMeasurable (fun v => f (G v, P (G v) v))
                  (Measure.map (fun q : (α → ℝ) × (α → ℝ) => fun x => if owner x = i then q.2 x else q.1 x)
                    ((prior D).prod (prior D))) := by
                rw [(hblock_mp i).map_eq]
                exact hF.aestronglyMeasurable
              have hh := integral_map (hblock_mp i).measurable.aemeasurable hm
              rw [(hblock_mp i).map_eq, integral_prod _ hFI] at hh
              refine hh.trans (integral_congr_ae (Filter.Eventually.of_forall (fun a => ?_)))
              apply integral_congr_ae
              apply Filter.Eventually.of_forall
              intro b
              have hGa : G (fun x => if owner x = i then b x else a x) = G a := by
                apply hGs
                intro x hx
                simp [hx]
              have hPb : P (G a) (fun x => if owner x = i then b x else a x) = P (G a) b := by
                apply hPs
                intro x hx
                simp [hx]
              simpa only [Function.comp_def, Prod.fst, Prod.snd, hGa, hPb]
            have hM_transition : ∀ (feas : Finset α → Prop) (T : Finset α → α → ℝ)
                (i : Fin n) (f : Finset α × Option α → ℝ),
                (∫ v, f (mStage D feas T owner v i,
                  bidderChoice D feas T owner (mStage D feas T owner v i) i v) ∂prior D) =
                ∫ v, ∫ b, f (mStage D feas T owner v i,
                  bidderChoice D feas T owner (mStage D feas T owner v i) i b) ∂prior D ∂prior D := by
              intro feas T i f
              exact hgroup_transition i _ _ (hstage_meas feas T i) (fun S => hchoice_meas feas T S i)
                (fun a b he => hstage_congr feas T i a b he i le_rfl)
                (fun S a b he => hchoice_congr feas T S i a b he) f
            have hcopies_transition : ∀ (feas : Finset α → Prop) (T : Finset α → α → ℝ)
                (i : Fin n) (f : Finset α × Option α → ℝ),
                (∫ v, f (copiesStage D feas T owner v i,
                  copiesChoice D feas T owner (copiesStage D feas T owner v i) i v) ∂prior D) =
                ∫ v, ∫ b, f (copiesStage D feas T owner v i,
                  copiesChoice D feas T owner (copiesStage D feas T owner v i) i b) ∂prior D ∂prior D := by
              intro feas T i f
              exact hgroup_transition i _ _ (hcopies_stage_meas feas T i) (fun S => hcopies_choice_meas feas T S i)
                (fun a b he => hcopies_stage_congr feas T i a b he i le_rfl)
                (fun S a b he => hcopies_choice_congr feas T S i a b he) f

            have hfin_telescope : ∀ (m : ℕ) (e : ℕ → ℝ),
                (∑ i : Fin m, (e (i.val + 1) - e i.val)) = e m - e 0 := by
              intro m
              induction m with
              | zero => intro e; simp
              | succ m ih =>
                intro e
                rw [Fin.sum_univ_succ]
                have hh := ih (fun k => e (k + 1))
                simpa only [Fin.val_zero, Fin.val_succ, zero_add] using (by linarith [hh] :
                  (e 1 - e 0) + (∑ i : Fin m, (e (i.val + 1 + 1) - e (i.val + 1))) = e (m + 1) - e 0)
            have hbellman_comparison : ∀ (feas : Finset α → Prop) (T : Finset α → α → ℝ)
                (C : ℕ → Finset α → ℝ), (∀ S, C n S = 0) →
                (∀ (i : Fin n) S, C i S = ∫ b,
                  (match copiesChoice D feas T owner S i b with
                  | none => C (i.val + 1) S
                  | some x => charge (price D feas T S x) + C (i.val + 1) (insert x S)) ∂prior D) →
                (∀ (i : Fin n) S b,
                  (match copiesChoice D feas T owner S i b with
                  | none => C (i.val + 1) S
                  | some x => charge (price D feas T S x) + C (i.val + 1) (insert x S)) ≤
                  (match bidderChoice D feas T owner S i b with
                  | none => C (i.val + 1) S
                  | some x => charge (price D feas T S x) + C (i.val + 1) (insert x S))) →
                copiesRevenue D feas T owner ≤ (mechM D feas T owner).revenue D := by
              intro feas T C hCn hBell hmin
              let F : Fin n → Finset α × Option α → ℝ := fun i q =>
                match q.2 with
                | none => C (i.val + 1) q.1
                | some x => charge (price D feas T q.1 x) + C (i.val + 1) (insert x q.1)
              let EM : ℕ → ℝ := fun k => ∫ v, C k (mStage D feas T owner v k) ∂prior D
              let EC : ℕ → ℝ := fun k => ∫ v, C k (copiesStage D feas T owner v k) ∂prior D
              let cp : (α → ℝ) → Fin n → ℝ := fun v i =>
                match copiesChoice D feas T owner (copiesStage D feas T owner v i) i v with
                | none => 0
                | some x => charge (price D feas T (copiesStage D feas T owner v i) x)
              have hM_C_int : ∀ k, Integrable (fun v => C k (mStage D feas T owner v k)) (prior D) := by
                intro k
                exact hfinite_state_int (fun q => C k q.1) (fun v => (mStage D feas T owner v k, none))
                  ((hstage_meas feas T k).prodMk measurable_const)
              have hC_C_int : ∀ k, Integrable (fun v => C k (copiesStage D feas T owner v k)) (prior D) := by
                intro k
                exact hfinite_state_int (fun q => C k q.1) (fun v => (copiesStage D feas T owner v k, none))
                  ((hcopies_stage_meas feas T k).prodMk measurable_const)
              have hcp_int : ∀ i, Integrable (fun v => cp v i) (prior D) := by
                intro i
                have hj : Measurable (fun q : Finset α × (α → ℝ) => copiesChoice D feas T owner q.1 i q.2) :=
                  measurable_from_prod_countable_right (fun S => hcopies_choice_meas feas T S i)
                exact hfinite_state_int (fun q => match q.2 with | none => 0 | some x => charge (price D feas T q.1 x)) _
                  ((hcopies_stage_meas feas T i).prodMk (hj.comp ((hcopies_stage_meas feas T i).prodMk measurable_id)))
              have hlocal : ∀ (i : Fin n) S,
                  C i S ≤ ∫ b, F i (S, bidderChoice D feas T owner S i b) ∂prior D := by
                intro i S
                rw [hBell i S]
                apply integral_mono
                · exact hfinite_state_int (F i) _ (measurable_const.prodMk (hcopies_choice_meas feas T S i))
                · exact hfinite_state_int (F i) _ (measurable_const.prodMk (hchoice_meas feas T S i))
                · exact fun b => hmin i S b
              have hMstep : ∀ i : Fin n,
                  EM i ≤ (∫ v, (mechM D feas T owner).pay v i ∂prior D) + EM (i.val + 1) := by
                intro i
                have hh : (∫ v, C i (mStage D feas T owner v i) ∂prior D) ≤
                    ∫ v, ∫ b, F i (mStage D feas T owner v i,
                      bidderChoice D feas T owner (mStage D feas T owner v i) i b) ∂prior D ∂prior D := by
                  apply integral_mono (hM_C_int i)
                  · exact hfinite_state_int (fun q => ∫ b, F i (q.1, bidderChoice D feas T owner q.1 i b) ∂prior D)
                      (fun v => (mStage D feas T owner v i, none)) ((hstage_meas feas T i).prodMk measurable_const)
                  · exact fun v => hlocal i _
                rw [← hM_transition feas T i (F i)] at hh
                have he : (fun v => F i (mStage D feas T owner v i,
                    bidderChoice D feas T owner (mStage D feas T owner v i) i v)) =
                    fun v => (mechM D feas T owner).pay v i + C (i.val + 1) (mStage D feas T owner v (i.val + 1)) := by
                  funext v
                  rw [mStage, dif_pos i.isLt]
                  simp only [Fin.eta]
                  cases hc : bidderChoice D feas T owner (mStage D feas T owner v i) i v <;>
                    simp [F, mechM, hc]
                rw [he, integral_add (hpay_int feas T i) (hM_C_int (i.val + 1))] at hh
                exact hh
              have hCstep : ∀ i : Fin n, EC i = (∫ v, cp v i ∂prior D) + EC (i.val + 1) := by
                intro i
                have hh : (∫ v, C i (copiesStage D feas T owner v i) ∂prior D) =
                    ∫ v, ∫ b, F i (copiesStage D feas T owner v i,
                      copiesChoice D feas T owner (copiesStage D feas T owner v i) i b) ∂prior D ∂prior D := by
                  apply integral_congr_ae
                  exact Filter.Eventually.of_forall (fun v => hBell i _)
                rw [← hcopies_transition feas T i (F i)] at hh
                have he : (fun v => F i (copiesStage D feas T owner v i,
                    copiesChoice D feas T owner (copiesStage D feas T owner v i) i v)) =
                    fun v => cp v i + C (i.val + 1) (copiesStage D feas T owner v (i.val + 1)) := by
                  funext v
                  rw [copiesStage, dif_pos i.isLt]
                  simp only [Fin.eta]
                  cases hc : copiesChoice D feas T owner (copiesStage D feas T owner v i) i v <;>
                    simp [F, cp, hc]
                rw [he, integral_add (hcp_int i) (hC_C_int (i.val + 1))] at hh
                exact hh
              have hMR : (mechM D feas T owner).revenue D = ∑ i, ∫ v, (mechM D feas T owner).pay v i ∂prior D :=
                integral_finsetSum _ (fun i _ => hpay_int feas T i)
              have hCR : copiesRevenue D feas T owner = ∑ i, ∫ v, cp v i ∂prior D := by
                have hfun : ∀ v, copiesPayment D feas T owner v = ∑ i, cp v i := by
                  intro v
                  unfold copiesPayment
                  apply Finset.sum_congr rfl
                  intro i hi
                  dsimp only [cp]
                  cases copiesChoice D feas T owner (copiesStage D feas T owner v i) i v <;> rfl
                unfold copiesRevenue
                simp_rw [hfun]
                exact integral_finsetSum Finset.univ (fun i _ => hcp_int i)
              have hMbound : EM 0 ≤ (mechM D feas T owner).revenue D + EM n := by
                have hh : 0 ≤ ∑ i : Fin n, ((∫ v, (mechM D feas T owner).pay v i ∂prior D) +
                    (EM (i.val + 1) - EM i)) :=
                  Finset.sum_nonneg (fun i _ => by have hi := hMstep i; linarith)
                rw [Finset.sum_add_distrib, hfin_telescope, ← hMR] at hh
                linarith
              have hCbound : EC 0 = copiesRevenue D feas T owner + EC n := by
                have hh : (∑ i : Fin n, ((∫ v, cp v i ∂prior D) + (EC (i.val + 1) - EC i))) = 0 := by
                  apply Finset.sum_eq_zero
                  intro i hi
                  have hh := hCstep i
                  linarith
                rw [Finset.sum_add_distrib, hfin_telescope, ← hCR] at hh
                linarith
              have hMn : EM n = 0 := by simp [EM, hCn]
              have hCn' : EC n = 0 := by simp [EC, hCn]
              have h0 : EM 0 = EC 0 := by simp [EM, EC, mStage, copiesStage]
              linarith

            have hsort_key : ∀ (i : Fin n) (key : α → WithTop ℝ),
                (sortGroup owner i key).Pairwise (fun x y => key x ≤ key y) := by
              intro i key
              let R : α → α → Prop := fun x y => key x < key y ∨
                (key x = key y ∧ Fintype.equivFin α x ≤ Fintype.equivFin α y)
              haveI : Std.Total R := ⟨by
                intro x y
                rcases lt_trichotomy (key x) (key y) with h | h | h
                · exact Or.inl (Or.inl h)
                · by_cases he : Fintype.equivFin α x ≤ Fintype.equivFin α y
                  · exact Or.inl (Or.inr ⟨h, he⟩)
                  · exact Or.inr (Or.inr ⟨h.symm, le_of_not_ge he⟩)
                · exact Or.inr (Or.inl h)⟩
              haveI : IsTrans α R := ⟨by
                intro x y z hxy hyz
                rcases hxy with hxy | ⟨hxy, hxy'⟩ <;> rcases hyz with hyz | ⟨hyz, hyz'⟩
                · exact Or.inl (hxy.trans hyz)
                · exact Or.inl (hxy.trans_le hyz.le)
                · exact Or.inl (hxy.le.trans_lt hyz)
                · exact Or.inr ⟨hxy.trans hyz, hxy'.trans hyz'⟩⟩
              exact (List.pairwise_insertionSort R _).imp (fun h => h.elim le_of_lt (fun h => h.1.le))
            have hfind_min : ∀ (L : List α) (key : α → WithTop ℝ) (P : α → Bool) (x : α),
                L.Pairwise (fun x y => key x ≤ key y) → L.find? P = some x →
                ∀ y ∈ L, P y = true → key x ≤ key y := by
              intro L key P x
              induction L with
              | nil => simp
              | cons z L ih =>
                intro hsort hx y hy hpy
                obtain ⟨hz, hL⟩ := List.pairwise_cons.mp hsort
                by_cases hpz : P z = true
                · have hzx : z = x := by simpa [hpz] using hx
                  subst z
                  rcases List.mem_cons.mp hy with rfl | hy
                  · exact le_rfl
                  · exact hz y hy
                · have hxl : L.find? P = some x := by simpa [hpz] using hx
                  rcases List.mem_cons.mp hy with rfl | hy
                  · exact (hpz hpy).elim
                  · exact ih hL hxl y hy hpy
            have hcharge_coe : ∀ (p : WithTop ℝ) (v : ℝ), p ≤ (v : WithTop ℝ) →
                (charge p : WithTop ℝ) = p := by
              intro p v hp
              obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_le_ne_top WithTop.coe_ne_top hp)
              rw [← hr]
              simp [charge]
            have hcopies_min_V : ∀ (feas : Finset α → Prop) (T : Finset α → α → ℝ)
                (i : Fin n) (S : Finset α) (b : α → ℝ),
                (match copiesChoice D feas T owner S i b with
                | none => V D feas T owner (i.val + 1) S
                | some x => charge (price D feas T S x) + V D feas T owner (i.val + 1) (insert x S)) ≤
                (match bidderChoice D feas T owner S i b with
                | none => V D feas T owner (i.val + 1) S
                | some x => charge (price D feas T S x) + V D feas T owner (i.val + 1) (insert x S)) := by
              intro feas T i S b
              cases hm : bidderChoice D feas T owner S i b with
              | none =>
                cases hc : copiesChoice D feas T owner S i b with
                | none => exact le_rfl
                | some x =>
                  have hx := hcopies_choice feas T S i b x hc
                  exact ((hchoice_none feas T S i b hm x hx.1) hx.2).elim
              | some y =>
                have hy := hchoice feas T S i b y hm
                cases hc : copiesChoice D feas T owner S i b with
                | none =>
                  have hn := List.find?_eq_none.mp hc y ((hsort_mem i _ y).mpr hy.1)
                  exact (hn (by simpa using hy.2.1)).elim
                | some x =>
                  have hx := hcopies_choice feas T S i b x hc
                  have hkey := hfind_min (advGroupOrder D feas T owner S i)
                    (fun z => price D feas T S z + ((V D feas T owner (i.val + 1) (insert z S) : ℝ) : WithTop ℝ))
                    (fun z => decide (price D feas T S z ≤ (b z : WithTop ℝ))) x (hsort_key i _) hc
                    y ((hsort_mem i _ y).mpr hy.1) (by simpa using hy.2.1)
                  rw [← hcharge_coe _ (b x) hx.2, ← hcharge_coe _ (b y) hy.2.1,
                    ← WithTop.coe_add, ← WithTop.coe_add] at hkey
                  exact WithTop.coe_le_coe.mp hkey

            have hcutoff_set : ∀ (p : WithTop ℝ), MeasurableSet {r : ℝ | p ≤ (r : WithTop ℝ)} := by
              intro p
              by_cases ht : p = ⊤
              · simp [ht]
              · obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp ht
                rw [← hr]
                convert (measurableSet_Ici : MeasurableSet (Set.Ici r)) using 1
                ext v
                simp only [Set.mem_setOf_eq, WithTop.coe_le_coe, Set.mem_Ici]
            have hcutoff_expect : ∀ (x : α) (p : WithTop ℝ) (a b : ℝ),
                (∫ r, if p ≤ (r : WithTop ℝ) then a else b ∂(D x).law) =
                  (1 - cdfTop (D x) p) * a + cdfTop (D x) p * b := by
              intro x p a b
              have hm := hcutoff_set p
              have hi : Integrable (fun r : ℝ => if p ≤ (r : WithTop ℝ) then a - b else 0) (D x).law := by
                apply Integrable.of_bound (Measurable.ite hm measurable_const measurable_const).aestronglyMeasurable ‖a - b‖
                exact Filter.Eventually.of_forall (fun r => by split_ifs <;> simp)
              have hh : (∫ r, if p ≤ (r : WithTop ℝ) then a - b else 0 ∂(D x).law) =
                  (1 - cdfTop (D x) p) * (a - b) := by
                have hh := integral_indicator_const (μ := (D x).law) (s := {r : ℝ | p ≤ (r : WithTop ℝ)}) (a - b) hm
                rw [htrade] at hh
                simpa only [Set.indicator_apply, Set.mem_setOf_eq, smul_eq_mul] using hh
              have he : (fun r : ℝ => if p ≤ (r : WithTop ℝ) then a else b) =
                  fun (r : ℝ) => (if p ≤ (r : WithTop ℝ) then a - b else 0) + b := by
                funext r
                split_ifs <;> ring
              rw [he, integral_add hi (integrable_const b), hh]
              simp only [integral_const, probReal_univ, one_smul]
              ring
            have hfind_price_meas : ∀ (L : List α) (p : α → WithTop ℝ),
                Measurable (fun v : α → ℝ => L.find? (fun x => decide (p x ≤ (v x : WithTop ℝ)))) := by
              intro L p
              induction L with
              | nil => exact measurable_const
              | cons x L ih =>
                have he : (fun v : α → ℝ => (x :: L).find? (fun y => decide (p y ≤ (v y : WithTop ℝ)))) =
                    fun v => if p x ≤ (v x : WithTop ℝ) then some x else L.find? (fun y => decide (p y ≤ (v y : WithTop ℝ))) := by
                  funext v
                  by_cases hx : p x ≤ (v x : WithTop ℝ) <;> simp [hx]
                rw [he]
                exact Measurable.ite ((hcutoff_set (p x)).preimage (measurable_pi_apply x)) measurable_const ih
            have hfind_cost_int : ∀ (L : List α) (p : α → WithTop ℝ) (f : α → ℝ) (c : ℝ),
                Integrable (fun v : α → ℝ => match L.find? (fun x => decide (p x ≤ (v x : WithTop ℝ))) with
                  | none => c | some x => f x) (prior D) := by
              intro L p f c
              exact hfinite_state_int (fun q => match q.2 with | none => c | some x => f x)
                (fun v => (∅, L.find? (fun x => decide (p x ≤ (v x : WithTop ℝ)))))
                (measurable_const.prodMk (hfind_price_meas L p))
            have hfind_expect_fold : ∀ (L : List α) (p : α → WithTop ℝ) (f : α → ℝ) (c : ℝ), L.Nodup →
                (∫ v : α → ℝ, match L.find? (fun x => decide (p x ≤ (v x : WithTop ℝ))) with
                  | none => c | some x => f x ∂prior D) =
                L.foldr (fun x z => cdfTop (D x) (p x) * z + (1 - cdfTop (D x) (p x)) * f x) c := by
              intro L p f c
              induction L with
              | nil => intro _; simp
              | cons x L ih =>
                intro hnd
                obtain ⟨hxn, hL⟩ := List.nodup_cons.mp hnd
                rw [hresample_integral x _ (hfind_cost_int (x :: L) p f c)]
                have hu : ∀ (v : α → ℝ) (r : ℝ), L.find? (fun y => decide (p y ≤ ((Function.update v x r) y : WithTop ℝ))) =
                    L.find? (fun y => decide (p y ≤ (v y : WithTop ℝ))) := by
                  intro v r
                  apply List.find?_congr
                  intro y hy
                  have hyx : y ≠ x := by intro h; subst y; exact hxn hy
                  simp only [Function.update_of_ne hyx]
                have hrow : ∀ v : α → ℝ,
                    (∫ r, match (x :: L).find? (fun y => decide (p y ≤ ((Function.update v x r) y : WithTop ℝ))) with
                      | none => c | some y => f y ∂(D x).law) =
                    cdfTop (D x) (p x) * (match L.find? (fun y => decide (p y ≤ (v y : WithTop ℝ))) with
                      | none => c | some y => f y) + (1 - cdfTop (D x) (p x)) * f x := by
                  intro v
                  have he : (fun r : ℝ => match (x :: L).find? (fun y => decide (p y ≤ ((Function.update v x r) y : WithTop ℝ))) with
                      | none => c | some y => f y) =
                      fun (r : ℝ) => if p x ≤ (r : WithTop ℝ) then f x else
                        match L.find? (fun y => decide (p y ≤ (v y : WithTop ℝ))) with | none => c | some y => f y := by
                    funext r
                    by_cases hx : p x ≤ (r : WithTop ℝ) <;> simp [hx, hu]
                  rw [he, hcutoff_expect]
                  ring
                simp_rw [hrow]
                rw [integral_add ((hfind_cost_int L p f c).const_mul _) (integrable_const _), integral_const_mul,
                  integral_const, probReal_univ, one_smul, ih hL, List.foldr_cons]
                try ring

            have hfold_formula : ∀ (L : List α) (F f : α → ℝ) (c : ℝ),
              L.foldr (fun x z => F x * z + (1 - F x) * f x) c =
                (∏ j : Fin L.length, F L[j]) * c +
                ∑ l : Fin L.length, (∏ j ∈ Finset.univ.filter (fun j : Fin L.length => j < l), F L[j]) *
                  (1 - F L[l]) * f L[l] := by
              intro L F f c
              classical
              induction L with
              | nil => simp
              | cons x L ih =>
                have hpre : ∀ l : Fin L.length,
                    (∏ j ∈ Finset.univ.filter (fun j : Fin (L.length + 1) => j < l.succ), F (x :: L)[j]) =
                      F x * ∏ j ∈ Finset.univ.filter (fun j : Fin L.length => j < l), F L[j] := by
                  intro l
                  rw [Finset.prod_filter, Fin.prod_univ_succ]
                  have h0 : (0 : Fin (L.length + 1)) < l.succ := by
                    change (0 : ℕ) < l.val + 1
                    omega
                  simp only [h0, if_true, Fin.succ_lt_succ_iff, Fin.getElem_fin, Fin.val_zero,
                    Fin.val_succ, List.getElem_cons_zero, List.getElem_cons_succ, ← Finset.prod_filter]
                rw [List.foldr_cons, ih]
                simp only [List.length_cons]
                rw [Fin.prod_univ_succ, Fin.sum_univ_succ]
                simp_rw [hpre]
                simp only [Fin.getElem_fin, Fin.val_zero, Fin.val_succ, List.getElem_cons_zero,
                  List.getElem_cons_succ, Fin.not_lt_zero, Finset.filter_false, Finset.prod_empty, one_mul]
                simp_rw [mul_assoc]
                rw [← Finset.mul_sum]
                ring
            have hsort_nodup : ∀ (i : Fin n) (key : α → WithTop ℝ), (sortGroup owner i key).Nodup := by
              intro i key
              unfold sortGroup
              exact (List.perm_insertionSort _ _).nodup_iff.mpr (Finset.nodup_toList _)
            have hVstep_expect : ∀ (feas : Finset α → Prop) (T : Finset α → α → ℝ)
                (i : Fin n) (cont : Finset α → ℝ) (A : Finset α),
                Vstep D feas T owner i cont A =
                ∫ b, (match (sortGroup owner i (fun x => price D feas T A x + ((cont (insert x A) : ℝ) : WithTop ℝ))).find?
                    (fun x => decide (price D feas T A x ≤ (b x : WithTop ℝ))) with
                  | none => cont A
                  | some x => charge (price D feas T A x) + cont (insert x A)) ∂prior D := by
              intro feas T i cont A
              let L := sortGroup owner i (fun x => price D feas T A x + ((cont (insert x A) : ℝ) : WithTop ℝ))
              have hh := hfind_expect_fold L (price D feas T A)
                (fun x => charge (price D feas T A x) + cont (insert x A)) (cont A) (hsort_nodup i _)
              rw [hfold_formula] at hh
              exact hh.symm
            have hV_recur : ∀ (feas : Finset α → Prop) (T : Finset α → α → ℝ) (i : Fin n) (A : Finset α),
                V D feas T owner i A = Vstep D feas T owner i (V D feas T owner (i.val + 1)) A := by
              intro feas T i A
              unfold V
              have he : n - i.val = (n - (i.val + 1)) + 1 := by omega
              rw [he, Vaux, dif_pos i.isLt]
            have hV_Bellman : ∀ (feas : Finset α → Prop) (T : Finset α → α → ℝ) (i : Fin n) (A : Finset α),
                V D feas T owner i A = ∫ b,
                  (match copiesChoice D feas T owner A i b with
                  | none => V D feas T owner (i.val + 1) A
                  | some x => charge (price D feas T A x) + V D feas T owner (i.val + 1) (insert x A)) ∂prior D := by
              intro feas T i A
              rw [hV_recur feas T i A, hVstep_expect]
              rfl
            have hcopies_le_M : ∀ (feas : Finset α → Prop) (T : Finset α → α → ℝ),
                copiesRevenue D feas T owner ≤ (mechM D feas T owner).revenue D := by
              intro feas T
              exact hbellman_comparison feas T (V D feas T owner) (fun S => by simp [V, Vaux])
                (hV_Bellman feas T) (hcopies_min_V feas T)

            have hOPT_prior_eq : ∀ (M : Matroid α),
                (∫ v, Single.optW M (fun x => (D x).phi (v x)) ∂prior D) =
                  Single.OPT M (fun x => (D x).wLaw) := by
              intro M
              have hm : AEStronglyMeasurable (Single.optW M)
                  ((prior D).map (fun v x => max ((D x).phi (v x)) 0)) := by
                rw [hmp.map_eq]
                exact (hopt_int M).aestronglyMeasurable
              have hh := integral_map hmp.measurable.aemeasurable hm
              rw [hmp.map_eq] at hh
              refine (integral_congr_ae (Filter.Eventually.of_forall (fun v => hsingle_clip_opt M _))).trans hh.symm
            have hInterOPT_prior_eq : ∀ (p : ℕ) (M : Fin p → Matroid α),
                (∫ v, Inter.OPT M (fun x => (D x).phi (v x)) ∂prior D) =
                  ∫ w, Inter.OPT M w ∂Measure.pi (fun x => (D x).wLaw) := by
              intro p M
              have hm : AEStronglyMeasurable (Inter.OPT M)
                  ((prior D).map (fun v x => max ((D x).phi (v x)) 0)) := by
                rw [hmp.map_eq]
                exact (hinteropt_int p M).aestronglyMeasurable
              have hh := integral_map hmp.measurable.aemeasurable hm
              rw [hmp.map_eq] at hh
              refine (integral_congr_ae (Filter.Eventually.of_forall (fun v => hinter_clip_opt p M _))).trans hh.symm

            have hgcard : ∀ (M : Matroid α), M.E = Set.univ → ∀ (A B G : Finset α), G ⊆ B \ A →
                M.Indep (↑(A ∪ G) : Set α) → (↑B : Set α) ⊆ M.closure (↑(A ∪ G) : Set α) →
                M.eRk (↑(A ∪ B) : Set α) = ((A.card + G.card : ℕ) : ℕ∞) := by
              intro M hE A B G hG hI hB
              have hb : M.IsBasis (↑(A ∪ G) : Set α) (↑(A ∪ B) : Set α) := by
                apply hI.isBasis_of_subset_of_subset_closure
                · exact_mod_cast Finset.union_subset_union_right (hG.trans Finset.sdiff_subset)
                · rw [Finset.coe_union]
                  apply Set.union_subset _ hB
                  refine Set.Subset.trans ?_ (M.subset_closure (↑(A ∪ G) : Set α) (by rw [hE]; exact Set.subset_univ _))
                  exact_mod_cast Finset.subset_union_left
              rw [hb.eRk_eq_encard, Set.encard_coe_eq_coe_finsetCard, Finset.card_union_of_disjoint]
              exact Finset.disjoint_left.mpr (fun x hx hx' => (Finset.mem_sdiff.mp (hG hx')).2 hx)
            have hgreedy : ∀ (M : Matroid α), M.E = Set.univ → ∀ (w : α → ℝ) (B : Finset α),
                ∃ G : Finset α → Finset α,
                  (∀ A : Finset α, M.Indep (↑A : Set α) → G A ⊆ B \ A ∧ M.Indep (↑(A ∪ G A) : Set α) ∧
                    (↑B : Set α) ⊆ M.closure (↑(A ∪ G A) : Set α)) ∧
                  ∀ c : ℝ, (∀ b ∈ B, c ≤ w b) →
                    (∀ A R : Finset α, R ⊆ B \ A → M.Indep (↑(A ∪ R) : Set α) →
                      (∑ x ∈ R, (w x - c)) ≤ ∑ x ∈ G A, (w x - c)) ∧
                    (∀ S T : Finset α, M.Indep (↑(S ∪ T) : Set α) →
                      (∑ x ∈ G (S ∪ T), (w x - c)) + (∑ x ∈ G (S ∩ T), (w x - c)) ≤
                        (∑ x ∈ G S, (w x - c)) + ∑ x ∈ G T, (w x - c)) := by
              intro M hE w B
              induction B using Finset.induction_on_min_value w with
              | empty =>
                refine ⟨fun _ => ∅, ?_, ?_⟩
                · intro A hA
                  simpa using hA
                · intro c hc
                  refine ⟨?_, ?_⟩
                  · intro A R hR _
                    have : R = ∅ := by simpa using hR
                    simp [this]
                  · intro S T _
                    simp
              | insert b B hb hmin ih =>
                obtain ⟨G, hG, hGc⟩ := ih
                let G' : Finset α → Finset α := fun A =>
                  if b ∈ M.closure (↑(A ∪ G A) : Set α) then G A else insert b (G A)
                have hG' : ∀ A : Finset α, M.Indep (↑A : Set α) → G' A ⊆ insert b B \ A ∧
                    M.Indep (↑(A ∪ G' A) : Set α) ∧
                    (↑(insert b B) : Set α) ⊆ M.closure (↑(A ∪ G' A) : Set α) := by
                  intro A hA
                  obtain ⟨h1, h2, h3⟩ := hG A hA
                  by_cases hcl : b ∈ M.closure (↑(A ∪ G A) : Set α)
                  · have he : G' A = G A := if_pos hcl
                    rw [he]
                    refine ⟨h1.trans (Finset.sdiff_subset_sdiff (Finset.subset_insert _ _) le_rfl), h2, ?_⟩
                    rw [Finset.coe_insert]
                    exact Set.insert_subset hcl h3
                  · have he : G' A = insert b (G A) := if_neg hcl
                    rw [he]
                    have hsub : (↑(A ∪ G A) : Set α) ⊆ M.closure (↑(A ∪ G A) : Set α) :=
                      M.subset_closure _ (by rw [hE]; exact Set.subset_univ _)
                    have hbA : b ∉ A := fun h => hcl (hsub (by simp [h]))
                    have hu : (↑(A ∪ insert b (G A)) : Set α) = insert b (↑(A ∪ G A) : Set α) := by
                      rw [Finset.union_insert, Finset.coe_insert]
                    refine ⟨?_, ?_, ?_⟩
                    · intro y hy
                      rcases Finset.mem_insert.mp hy with rfl | hy
                      · simp [hbA]
                      · have := Finset.mem_sdiff.mp (h1 hy)
                        simp [this.1, this.2]
                    · rw [hu, h2.insert_indep_iff]
                      left
                      exact ⟨by rw [hE]; exact Set.mem_univ _, hcl⟩
                    · rw [hu, Finset.coe_insert]
                      apply Set.insert_subset
                      · exact M.subset_closure _ (by rw [hE]; exact Set.subset_univ _) (Set.mem_insert _ _)
                      · exact h3.trans (M.closure_subset_closure (Set.subset_insert _ _))
                refine ⟨G', hG', ?_⟩
                intro c hc
                have hcb : c ≤ w b := hc b (Finset.mem_insert_self _ _)
                have hGw := hGc (w b) hmin
                have hbG : ∀ A : Finset α, M.Indep (↑A : Set α) → b ∉ G A := by
                  intro A hA h
                  exact hb (Finset.mem_sdiff.mp ((hG A hA).1 h)).1
                have hdecomp : ∀ R : Finset α, (∑ x ∈ R, (w x - c)) = (∑ x ∈ R, (w x - w b)) + (w b - c) * R.card := by
                  intro R
                  rw [mul_comm, ← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_add_distrib]
                  apply Finset.sum_congr rfl
                  intro x hx
                  ring
                have hG'w : ∀ A : Finset α, M.Indep (↑A : Set α) →
                    (∑ x ∈ G' A, (w x - w b)) = ∑ x ∈ G A, (w x - w b) := by
                  intro A hA
                  by_cases hcl : b ∈ M.closure (↑(A ∪ G A) : Set α)
                  · simp only [G', if_pos hcl]
                  · simp only [G', if_neg hcl]
                    rw [Finset.sum_insert (hbG A hA)]
                    ring
                have hrk : ∀ A : Finset α, M.Indep (↑A : Set α) →
                    M.eRk (↑(A ∪ insert b B) : Set α) = ((A.card + (G' A).card : ℕ) : ℕ∞) := by
                  intro A hA
                  obtain ⟨h1, h2, h3⟩ := hG' A hA
                  exact hgcard M hE A _ _ h1 h2 h3
                refine ⟨?_, ?_⟩
                · intro A R hR hI
                  have hA : M.Indep (↑A : Set α) := hI.subset (by exact_mod_cast Finset.subset_union_left)
                  have hcard : R.card ≤ (G' A).card := by
                    have h1 := hI.encard_le_eRk_of_subset
                      (show (↑(A ∪ R) : Set α) ⊆ ↑(A ∪ insert b B) by
                        exact_mod_cast Finset.union_subset_union_right (hR.trans Finset.sdiff_subset))
                    rw [hrk A hA, Set.encard_coe_eq_coe_finsetCard, Finset.card_union_of_disjoint
                      (Finset.disjoint_left.mpr (fun x hx hx' => (Finset.mem_sdiff.mp (hR hx')).2 hx))] at h1
                    have h2 : A.card + R.card ≤ A.card + (G' A).card := by exact_mod_cast h1
                    omega
                  have hRe : (∑ x ∈ R, (w x - w b)) ≤ ∑ x ∈ G A, (w x - w b) := by
                    have he : (∑ x ∈ R, (w x - w b)) = ∑ x ∈ R.erase b, (w x - w b) := by
                      symm
                      apply Finset.sum_subset (Finset.erase_subset _ _)
                      intro x hx hx'
                      have : x = b := by
                        by_contra h
                        exact hx' (Finset.mem_erase.mpr ⟨h, hx⟩)
                      rw [this, sub_self]
                    rw [he]
                    apply hGw.1
                    · intro y hy
                      have h1 := Finset.mem_erase.mp hy
                      have h2 := Finset.mem_sdiff.mp (hR h1.2)
                      rcases Finset.mem_insert.mp h2.1 with h | h
                      · exact (h1.1 h).elim
                      · exact Finset.mem_sdiff.mpr ⟨h, h2.2⟩
                    · exact hI.subset (by exact_mod_cast Finset.union_subset_union_right (Finset.erase_subset _ _))
                  rw [hdecomp R, hdecomp (G' A), hG'w A hA]
                  have : (R.card : ℝ) ≤ (G' A).card := by exact_mod_cast hcard
                  have := mul_le_mul_of_nonneg_left this (sub_nonneg.mpr hcb)
                  linarith
                · intro S T hI
                  have hS : M.Indep (↑S : Set α) := hI.subset (by exact_mod_cast Finset.subset_union_left)
                  have hT : M.Indep (↑T : Set α) := hI.subset (by exact_mod_cast Finset.subset_union_right)
                  have hST : M.Indep (↑(S ∩ T) : Set α) := hS.subset (by exact_mod_cast Finset.inter_subset_left)
                  have hcard : (G' (S ∪ T)).card + (G' (S ∩ T)).card ≤ (G' S).card + (G' T).card := by
                    have h1 := M.eRk_inter_add_eRk_union_le (↑(S ∪ insert b B) : Set α) (↑(T ∪ insert b B) : Set α)
                    have h2 : ((↑(S ∪ insert b B) : Set α) ∩ ↑(T ∪ insert b B)) = ↑((S ∩ T) ∪ insert b B) := by
                      rw [← Finset.coe_inter]; congr 1; ext y; simp only [Finset.mem_inter, Finset.mem_union]; exact and_or_right.symm
                    have h3 : ((↑(S ∪ insert b B) : Set α) ∪ ↑(T ∪ insert b B)) = ↑((S ∪ T) ∪ insert b B) := by
                      rw [← Finset.coe_union]; congr 1; ext y; simp only [Finset.mem_union]; exact or_or_distrib_right.symm
                    rw [h2, h3, hrk _ hST, hrk _ hI, hrk _ hS, hrk _ hT] at h1
                    have h4 : (S ∩ T).card + (G' (S ∩ T)).card + ((S ∪ T).card + (G' (S ∪ T)).card) ≤
                        S.card + (G' S).card + (T.card + (G' T).card) := by exact_mod_cast h1
                    have h5 := Finset.card_union_add_card_inter S T
                    omega
                  rw [hdecomp (G' (S ∪ T)), hdecomp (G' (S ∩ T)), hdecomp (G' S), hdecomp (G' T),
                    hG'w _ hS, hG'w _ hT, hG'w _ hI, hG'w _ hST]
                  have h1 := hGw.2 S T hI
                  have h2 : ((G' (S ∪ T)).card : ℝ) + (G' (S ∩ T)).card ≤ (G' S).card + (G' T).card := by
                    exact_mod_cast hcard
                  have := mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr hcb)
                  linarith
            have hwt_submod : ∀ (M : Matroid α), M.E = Set.univ → ∀ (w : α → ℝ), (∀ x, 0 ≤ w x) →
                ∀ (B : Finset α) (f : Finset α → Finset α),
                (∀ A : Finset α, M.Indep (↑A : Set α) → f A ⊆ B \ A ∧ M.Indep (↑(A ∪ f A) : Set α) ∧
                  ∀ R : Finset α, R ⊆ B \ A → M.Indep (↑(A ∪ R) : Set α) →
                    (↑B : Set α) ⊆ M.closure (↑(A ∪ R) : Set α) → Single.wt w R ≤ Single.wt w (f A)) →
                ∀ S T : Finset α, M.Indep (↑(S ∪ T) : Set α) →
                  Single.wt w (f (S ∪ T)) + Single.wt w (f (S ∩ T)) ≤ Single.wt w (f S) + Single.wt w (f T) := by
              intro M hE w hw B f hf S T hI
              obtain ⟨G, hG, hGc⟩ := hgreedy M hE w B
              have h0 := hGc 0 (fun b _ => hw b)
              simp only [sub_zero] at h0
              have he : ∀ A : Finset α, M.Indep (↑A : Set α) → Single.wt w (f A) = ∑ x ∈ G A, w x := by
                intro A hA
                obtain ⟨h1, h2, h3⟩ := hf A hA
                obtain ⟨g1, g2, g3⟩ := hG A hA
                exact le_antisymm (h0.1 A (f A) h1 h2) (h3 (G A) g1 g2 g3)
              have hS : M.Indep (↑S : Set α) := hI.subset (by exact_mod_cast Finset.subset_union_left)
              have hT : M.Indep (↑T : Set α) := hI.subset (by exact_mod_cast Finset.subset_union_right)
              have hST : M.Indep (↑(S ∩ T) : Set α) := hS.subset (by exact_mod_cast Finset.inter_subset_left)
              rw [he _ hI, he _ hST, he _ hS, he _ hT]
              exact h0.2 S T hI
            have hbalance : ∀ (J : Finset α) (f : Finset α → ℝ)
                (hf : ∀ S T, S ⊆ J → T ⊆ J → f (S ∪ T) + f (S ∩ T) ≤ f S + f T)
                (hnonneg : ∀ S, S ⊆ J → 0 ≤ f S),
                ∀ (A V : Finset α), A ∪ V ⊆ J → Disjoint A V →
                ∀ P : α → Finset α, (∀ x ∈ V, P x ⊆ A) →
                  (∑ x ∈ V, (f (P x) - f (insert x (P x)))) ≤ f A := by
              intro J f hf hnonneg
              have hmarg : ∀ (S T : Finset α) (x : α), S ⊆ T → insert x T ⊆ J → x ∉ T →
                  f S - f (insert x S) ≤ f T - f (insert x T) := by
                intro S T x hST hTJ hx
                have hS : insert x S ⊆ J := (Finset.insert_subset_insert x hST).trans hTJ
                have hT : T ⊆ J := (Finset.subset_insert x T).trans hTJ
                have hh := hf (insert x S) T hS hT
                have hu : insert x S ∪ T = insert x T := by
                  ext y
                  simp only [Finset.mem_union, Finset.mem_insert]
                  constructor
                  · rintro ((rfl | hy) | hy)
                    · exact Or.inl rfl
                    · exact Or.inr (hST hy)
                    · exact Or.inr hy
                  · rintro (rfl | hy)
                    · exact Or.inl (Or.inl rfl)
                    · exact Or.inr hy
                have hi : insert x S ∩ T = S := by
                  ext y
                  simp only [Finset.mem_inter, Finset.mem_insert]
                  constructor
                  · rintro ⟨rfl | hy, hyT⟩
                    · exact (hx hyT).elim
                    · exact hy
                  · intro hy
                    exact ⟨Or.inr hy, hST hy⟩
                rw [hu, hi] at hh
                linarith
              have hsum : ∀ (A V : Finset α), A ∪ V ⊆ J → Disjoint A V →
                  (∑ x ∈ V, (f A - f (insert x A))) ≤ f A - f (A ∪ V) := by
                intro A V
                induction V using Finset.induction_on with
                | empty => intro hJ hd; simp
                | @insert x V hx ih =>
                  intro hJ hd
                  have hAV : A ∪ V ⊆ J := (Finset.union_subset_union_right (Finset.subset_insert x V)).trans hJ
                  have hdV : Disjoint A V := hd.mono_right (Finset.subset_insert x V)
                  have hxA : x ∉ A := fun h => Finset.disjoint_left.mp hd h (Finset.mem_insert_self x V)
                  have hxAV : x ∉ A ∪ V := by simp [hxA, hx]
                  have hJ' : insert x (A ∪ V) ⊆ J := by simpa [Finset.union_insert] using hJ
                  have hm := hmarg A (A ∪ V) x Finset.subset_union_left hJ' hxAV
                  have hi := ih hAV hdV
                  rw [Finset.sum_insert hx]
                  have he : A ∪ insert x V = insert x (A ∪ V) := by ext y; simp
                  rw [he]
                  linarith
              intro A V hJ hd P hP
              have hA : A ⊆ J := Finset.subset_union_left.trans hJ
              have hle : (∑ x ∈ V, (f (P x) - f (insert x (P x)))) ≤
                  ∑ x ∈ V, (f A - f (insert x A)) := by
                apply Finset.sum_le_sum
                intro x hx
                apply hmarg (P x) A x (hP x hx)
                · exact (Finset.insert_subset_iff.mpr ⟨hJ (Finset.mem_union_right A hx), Finset.subset_union_left.trans hJ⟩)
                · exact fun hxa => Finset.disjoint_left.mp hd hxa hx
              have hsum' := hsum A V hJ hd
              have hp := hnonneg (A ∪ V) hJ
              linarith
            have hwt_meas : ∀ S : Finset α, Measurable (fun w : α → ℝ => Single.wt w S) := by
              intro S
              unfold Single.wt
              fun_prop
            have hind_int : ∀ (x : α) (c : ℝ) (R : (α → ℝ) → Finset α), Measurable R →
                Integrable (fun w => if x ∈ R w then w x - c else 0) (Measure.pi (fun x => (D x).wLaw)) := by
              intro x c R hR
              convert ((hw_coord_int x).sub (integrable_const c)).indicator
                  (measurableSet_setOf.mpr ((measurable_finset_mem x).comp hR)) using 1 <;>
                  first | rfl | (funext w; simp [Set.indicator_apply])
            have hwt_dynamic_int : ∀ (R : (α → ℝ) → Finset α), Measurable R →
                Integrable (fun w => Single.wt w (R w)) (Measure.pi (fun x => (D x).wLaw)) := by
              intro R hR
              have hh := integrable_finsetSum Finset.univ (fun x _ => hind_int x 0 R hR)
              convert hh using 1 <;> first
              | rfl
              | (funext w; unfold Single.wt; simp only [sub_zero]; rw [← Finset.sum_filter]; congr 1; ext x; simp)
            have hfind_none_switch : ∀ (L : List α) (P Q : α → Bool) (x : α),
                L.find? P = none → x ∈ L → Q x = true →
                (∀ y, y ≠ x → P y = Q y) → L.find? Q = some x := by
              intro L P Q x
              induction L with
              | nil => simp
              | cons y L ih =>
                intro hp hx hqx he
                have hpy : ¬ P y = true := by
                  have := List.find?_eq_none.mp hp y (by simp)
                  exact this
                have hpl : L.find? P = none := by simpa [hpy] using hp
                by_cases hyx : y = x
                · subst y
                  simp [hqx]
                · have hqy : ¬ Q y = true := by rw [← he y hyx]; exact hpy
                  have hxL : x ∈ L := by
                    rcases List.mem_cons.mp hx with h | h
                    · exact (hyx h.symm).elim
                    · exact h
                  simpa [hqy] using ih hpl hxL hqx he
            have hprophet : ∀ (feas : Finset α → Prop) (T : Finset α → α → ℝ) (P : Finset α → ℝ)
                (U : Finset α → (α → ℝ) → Finset α),
                IsUnitDemand feas owner → feas ∅ → (∀ S S', S ⊆ S' → feas S' → feas S) →
                (∀ A x, 0 ≤ T A x) → (∀ A x, T A x = P A - P (insert x A)) →
                (∀ A, Measurable (U A)) →
                (∀ A w, feas A → Disjoint A (U A w) ∧ feas (A ∪ U A w)) →
                (∀ A W, feas (A ∪ W) → Disjoint A W → ∀ S : α → Finset α, (∀ x ∈ W, S x ⊆ A) →
                  (∑ x ∈ W, T (S x) x) ≤ P A) →
                (P ∅ - ∫ v, P (copiesAlloc D feas T owner v) ∂prior D ≤ copiesRevenue D feas T owner) ∧
                (P ∅ - (∫ v, P (copiesAlloc D feas T owner v) ∂prior D) +
                  ((∫ v, (∫ w, Single.wt w (U (copiesAlloc D feas T owner v) w) ∂Measure.pi (fun x => (D x).wLaw)) ∂prior D) -
                    ∫ v, P (copiesAlloc D feas T owner v) ∂prior D) ≤ copiesRevenue D feas T owner) := by
              intro feas T P U hUD hf0 hdown hT hTP hUm hUf hbal
              let S : (α → ℝ) → α → Finset α := fun v x => copiesStage D feas T owner v (owner x)
              let C : (α → ℝ) → α → Prop := fun v x => copiesChoice D feas T owner (S v x) (owner x) v = some x
              let q : α → (α → ℝ) → ℝ := fun x v => if C v x then max ((D x).phi (v x)) 0 else 0
              let t : α → (α → ℝ) → ℝ := fun x v => if C v x then T (S v x) x else 0
              have hmem : ∀ v x, x ∈ copiesAlloc D feas T owner v ↔ C v x := by
                intro v x
                have he := congrArg (fun S : Finset α => x ∈ S)
                  (hcopies_stage_filter feas T v (owner x) n)
                simpa [C, S, copiesAlloc, (owner x).isLt] using Iff.of_eq he
              have hSsub : ∀ v x, S v x ⊆ copiesAlloc D feas T owner v := by
                intro v x
                have hmono : ∀ k m, k ≤ m → copiesStage D feas T owner v k ⊆ copiesStage D feas T owner v m := by
                  intro k m hkm
                  induction m, hkm using Nat.le_induction with
                  | base => exact le_rfl
                  | succ m hkm ih =>
                    refine ih.trans ?_
                    rw [copiesStage]
                    split_ifs
                    · split
                      · exact Finset.subset_insert _ _
                      · exact le_rfl
                    · exact le_rfl
                exact hmono _ _ (owner x).isLt.le
              have hstage_feas : ∀ v k, feas (copiesStage D feas T owner v k) := by
                intro v k
                induction k with
                | zero => exact hf0
                | succ k ih =>
                  rw [copiesStage]
                  split_ifs with hk
                  · split
                    next x hx =>
                      exact (hprice feas T _ x (v x) (hcopies_choice feas T _ _ v x hx).2).1
                    next => exact ih
                  · exact ih
              have hq : ∀ x, Integrable (q x) (prior D) := by
                intro x
                convert (hclip_coord_prior_int x).indicator (hcopies_event_meas feas T x) using 1 <;>
                  first | rfl | (funext v; simp [q, C, S, Set.indicator_apply])
              have ht : ∀ x, Integrable (t x) (prior D) := by
                intro x
                have hm : Measurable (t x) := by
                  apply Measurable.ite (hcopies_event_meas feas T x)
                  · exact (measurable_of_countable (fun A : Finset α => T A x)).comp
                      (hcopies_stage_meas feas T (owner x))
                  · exact measurable_const
                obtain ⟨B, hB⟩ := (Set.finite_range (fun A : Finset α => ‖T A x‖)).bddAbove
                apply Integrable.of_bound hm.aestronglyMeasurable (max B 0)
                apply Filter.Eventually.of_forall
                intro v
                dsimp only [t]
                split_ifs
                · exact (hB (Set.mem_range_self _)).trans (le_max_left _ _)
                · simpa using le_max_right B 0
              have hcredit : ∀ v, (∑ x, t x v) = P ∅ - P (copiesAlloc D feas T owner v) := by
                intro v
                have h1 : (∑ x, t x v) = ∑ i : Fin n, (P (copiesStage D feas T owner v i.val) -
                    P (copiesStage D feas T owner v (i.val + 1))) := by
                  rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ) (g := owner)
                    (fun x _ => Finset.mem_univ (owner x))]
                  apply Finset.sum_congr rfl
                  intro i hi
                  have hs : copiesStage D feas T owner v (i.val + 1) =
                      match copiesChoice D feas T owner (copiesStage D feas T owner v i.val) i v with
                      | none => copiesStage D feas T owner v i.val
                      | some x => insert x (copiesStage D feas T owner v i.val) := by
                    rw [copiesStage, dif_pos i.isLt]
                    simp only [Fin.eta]
                    cases copiesChoice D feas T owner (copiesStage D feas T owner v i.val) i v <;> rfl
                  rw [hs]
                  cases hc : copiesChoice D feas T owner (copiesStage D feas T owner v i.val) i v with
                  | none =>
                    simp only [sub_self]
                    apply Finset.sum_eq_zero
                    intro x hx
                    have hox := (Finset.mem_filter.mp hx).2
                    simp [t, C, S, hox, hc]
                  | some x =>
                    have hox := (hcopies_choice feas T _ i v x hc).1
                    rw [Finset.sum_eq_single x]
                    · simp [t, C, S, hox, hc, hTP]
                    · intro y hy hyx
                      have hoy := (Finset.mem_filter.mp hy).2
                      simp [t, C, S, hoy, hc, Ne.symm hyx]
                    · intro hnot
                      exact (hnot (by simp [hox])).elim
                rw [h1]
                have hh := hfin_telescope n (fun k => P (copiesStage D feas T owner v k))
                rw [Finset.sum_sub_distrib] at hh ⊢
                rw [show copiesStage D feas T owner v 0 = ∅ from rfl] at hh
                change _ = P ∅ - P (copiesStage D feas T owner v n)
                linarith
              have hq_sum : ∀ v, (∑ x ∈ copiesAlloc D feas T owner v, max ((D x).phi (v x)) 0) = ∑ x, q x v := by
                intro v
                simp only [q, ← hmem]
                rw [← Finset.sum_filter]
                congr 1
                ext x
                simp
              have hPint : ∀ f : Finset α → ℝ, Integrable (fun v => f (copiesAlloc D feas T owner v)) (prior D) := by
                intro f
                exact hfinite_state_int (fun q => f q.1) (fun v => (copiesStage D feas T owner v n, none))
                  ((hcopies_stage_meas feas T n).prodMk measurable_const)
              have hrev : copiesRevenue D feas T owner = (∑ x, ∫ v, (q x v - t x v) ∂prior D) +
                  (P ∅ - ∫ v, P (copiesAlloc D feas T owner v) ∂prior D) := by
                rw [hcopies_virtual_eq feas T hT]
                simp_rw [hq_sum]
                rw [integral_finsetSum _ (fun x _ => hq x)]
                have h2 : (P ∅ - ∫ v, P (copiesAlloc D feas T owner v) ∂prior D) = ∑ x, ∫ v, t x v ∂prior D := by
                  rw [← integral_finsetSum _ (fun x _ => ht x)]
                  simp_rw [hcredit]
                  rw [integral_sub (integrable_const _) (hPint P), integral_const, probReal_univ, one_smul]
                rw [h2, ← Finset.sum_add_distrib]
                apply Finset.sum_congr rfl
                intro x _
                rw [integral_sub (hq x) (ht x)]
                ring
              have hSup : ∀ v x r, S (Function.update v x r) x = S v x := fun v x r =>
                hcopies_stage_update feas T x v r
              have hslice_nonneg : ∀ v x, ∀ᵐ r ∂(D x).law,
                  0 ≤ q x (Function.update v x r) - t x (Function.update v x r) := by
                intro v x
                filter_upwards [hinv_ae x (T (S v x) x)] with r hr
                by_cases hc : C (Function.update v x r) x
                · have h1 : price D feas T (S v x) x ≤ (r : WithTop ℝ) := by
                    have := (hcopies_choice feas T _ _ _ x hc).2
                    rw [hSup] at this
                    simpa using this
                  have hf := (hprice feas T _ x r h1).1
                  rw [price, if_pos hf] at h1
                  have h2 := hr.mp h1
                  simp only [q, t, if_pos hc, hSup, Function.update_self]
                  have := le_max_left ((D x).phi r) 0
                  linarith
                · simp only [q, t, if_neg hc, sub_self, le_refl]
              have hslice : ∀ v x,
                  (∫ w, (if x ∈ U (copiesAlloc D feas T owner v) w then w x - T (S v x) x else 0)
                    ∂Measure.pi (fun x => (D x).wLaw)) ≤
                  ∫ r, (q x (Function.update v x r) - t x (Function.update v x r)) ∂(D x).law := by
                intro v x
                have hAf : feas (copiesAlloc D feas T owner v) := hstage_feas v n
                by_cases hreach : copiesChoice D feas T owner (S v x) (owner x) v = none ∧ feas (insert x (S v x))
                · obtain ⟨hnone, hf⟩ := hreach
                  have hCiff : ∀ r : ℝ, price D feas T (S v x) x ≤ (r : WithTop ℝ) → C (Function.update v x r) x := by
                    intro r hr
                    simp only [C, hSup]
                    apply hfind_none_switch _ _ _ x hnone
                    · exact (hsort_mem _ _ x).mpr rfl
                    · simpa using hr
                    · intro y hy
                      simp only [Function.update_of_ne hy]
                  have hint0 : Integrable (fun r => max (max ((D x).phi r) 0 - T (S v x) x) 0) (D x).law :=
                    (((hclip_int x).sub (integrable_const _)).sup (integrable_const 0))
                  have heq1 : (∫ r, max (max ((D x).phi r) 0 - T (S v x) x) 0 ∂(D x).law) =
                      ∫ w, max (w x - T (S v x) x) 0 ∂Measure.pi (fun x => (D x).wLaw) := by
                    have hm1 : Measurable (fun y : ℝ => max (y - T (S v x) x) 0) := by fun_prop
                    have h1 : (∫ y, max (y - T (S v x) x) 0 ∂((D x).law.map (fun r => max ((D x).phi r) 0))) =
                        ∫ r, max (max ((D x).phi r) 0 - T (S v x) x) 0 ∂(D x).law :=
                      integral_map ((D x).measurable_phi.max measurable_const).aemeasurable hm1.aestronglyMeasurable
                    have h2 : (∫ y, max (y - T (S v x) x) 0 ∂((Measure.pi (fun x => (D x).wLaw)).map (Function.eval x))) =
                        ∫ w, max (w x - T (S v x) x) 0 ∂Measure.pi (fun x => (D x).wLaw) :=
                      integral_map (measurePreserving_eval (fun x => (D x).wLaw) x).measurable.aemeasurable
                        hm1.aestronglyMeasurable
                    rw [(measurePreserving_eval (fun x => (D x).wLaw) x).map_eq] at h2
                    exact h1.symm.trans h2
                  calc _ ≤ ∫ w, max (w x - T (S v x) x) 0 ∂Measure.pi (fun x => (D x).wLaw) := by
                        apply integral_mono
                        · exact hind_int x (T (S v x) x) _ (hUm _)
                        · exact ((hw_coord_int x).sub (integrable_const _)).sup (integrable_const 0)
                        · intro w
                          dsimp only
                          split_ifs
                          · exact le_max_left _ _
                          · exact le_max_right _ _
                    _ = ∫ r, max (max ((D x).phi r) 0 - T (S v x) x) 0 ∂(D x).law := heq1.symm
                    _ ≤ _ := by
                        apply integral_mono_of_nonneg
                        · exact Filter.Eventually.of_forall (fun r => le_max_right _ _)
                        · by_cases hi : Integrable (fun r => q x (Function.update v x r) - t x (Function.update v x r)) (D x).law
                          · exact hi
                          · exfalso
                            apply hi
                            have hae : (fun r => max (max ((D x).phi r) 0 - T (S v x) x) 0) =ᵐ[(D x).law]
                                (fun r => q x (Function.update v x r) - t x (Function.update v x r)) := by
                              filter_upwards [hinv_ae x (T (S v x) x)] with r hr
                              have hp : price D feas T (S v x) x = (D x).phiInv (T (S v x) x) := by
                                rw [price, if_pos hf]
                              by_cases hc : C (Function.update v x r) x
                              · have h1 : price D feas T (S v x) x ≤ (r : WithTop ℝ) := by
                                  have := (hcopies_choice feas T _ _ _ x hc).2
                                  rw [hSup] at this
                                  simpa using this
                                rw [hp] at h1
                                have h2 := hr.mp h1
                                simp only [q, t, if_pos hc, hSup, Function.update_self]
                                have := le_max_left ((D x).phi r) 0
                                exact max_eq_left (by linarith)
                              · have h1 : ¬ T (S v x) x ≤ (D x).phi r := by
                                  intro h
                                  apply hc
                                  apply hCiff
                                  rw [hp]
                                  exact hr.mpr h
                                simp only [q, t, if_neg hc, sub_self]
                                apply max_eq_right
                                have : max ((D x).phi r) 0 ≤ T (S v x) x := max_le (le_of_not_ge h1) (hT _ _)
                                linarith
                            exact hint0.congr hae
                        · filter_upwards [hinv_ae x (T (S v x) x)] with r hr
                          have hp : price D feas T (S v x) x = (D x).phiInv (T (S v x) x) := by
                            rw [price, if_pos hf]
                          by_cases hc : C (Function.update v x r) x
                          · have h1 : price D feas T (S v x) x ≤ (r : WithTop ℝ) := by
                              have := (hcopies_choice feas T _ _ _ x hc).2
                              rw [hSup] at this
                              simpa using this
                            rw [hp] at h1
                            have h2 := hr.mp h1
                            simp only [q, t, if_pos hc, hSup, Function.update_self]
                            have := le_max_left ((D x).phi r) 0
                            exact (max_eq_left (by linarith)).le
                          · have h1 : ¬ T (S v x) x ≤ (D x).phi r := by
                              intro h
                              apply hc
                              apply hCiff
                              rw [hp]
                              exact hr.mpr h
                            simp only [q, t, if_neg hc, sub_self]
                            apply max_le _ le_rfl
                            have : max ((D x).phi r) 0 ≤ T (S v x) x := max_le (le_of_not_ge h1) (hT _ _)
                            linarith
                · have hnot : ∀ w, x ∉ U (copiesAlloc D feas T owner v) w := by
                    intro w hx
                    obtain ⟨hd, hfu⟩ := hUf _ w hAf
                    have hxA : x ∉ copiesAlloc D feas T owner v := fun h => Finset.disjoint_left.mp hd h hx
                    apply hreach
                    refine ⟨?_, ?_⟩
                    · cases hc : copiesChoice D feas T owner (S v x) (owner x) v with
                      | none => rfl
                      | some y =>
                        exfalso
                        have hoy := (hcopies_choice feas T _ _ v y hc).1
                        have hyA : y ∈ copiesAlloc D feas T owner v := by
                          rw [hmem]
                          have : S v y = S v x := by simp only [S, hoy]
                          simp only [C, this, hoy, hc]
                        have hcard := Finset.card_le_one.mp (hUD _ hfu (owner x)) x
                          (Finset.mem_filter.mpr ⟨Finset.mem_union_right _ hx, rfl⟩) y
                          (Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hyA, hoy⟩)
                        rw [hcard] at hxA
                        exact hxA hyA
                    · apply hdown _ _ _ hfu
                      apply Finset.insert_subset (Finset.mem_union_right _ hx)
                      exact (hSsub v x).trans Finset.subset_union_left
                  simp only [hnot, if_false, integral_zero]
                  exact integral_nonneg_of_ae (hslice_nonneg v x)
              have hres : ∀ x, (∫ v, (q x v - t x v) ∂prior D) =
                  ∫ v, ∫ r, (q x (Function.update v x r) - t x (Function.update v x r)) ∂(D x).law ∂prior D := by
                intro x
                exact hresample_integral x (fun v => q x v - t x v) ((hq x).sub (ht x))
              have hgint : ∀ x, Integrable (fun v => ∫ r, (q x (Function.update v x r) - t x (Function.update v x r)) ∂(D x).law)
                  (prior D) := by
                intro x
                exact ((hresample x).integrable_comp_of_integrable ((hq x).sub (ht x))).integral_prod_left
              constructor
              · rw [hrev]
                have : 0 ≤ ∑ x, ∫ v, (q x v - t x v) ∂prior D := by
                  apply Finset.sum_nonneg
                  intro x _
                  rw [hres]
                  apply integral_nonneg
                  intro v
                  exact integral_nonneg_of_ae (hslice_nonneg v x)
                linarith
              · have hkey : (∫ v, (∫ w, Single.wt w (U (copiesAlloc D feas T owner v) w) ∂Measure.pi (fun x => (D x).wLaw)) ∂prior D) -
                    (∫ v, P (copiesAlloc D feas T owner v) ∂prior D) ≤ ∑ x, ∫ v, (q x v - t x v) ∂prior D := by
                  rw [← integral_sub (hPint (fun A => ∫ w, Single.wt w (U A w) ∂Measure.pi (fun x => (D x).wLaw))) (hPint P)]
                  simp_rw [hres]
                  rw [← integral_finsetSum _ (fun x _ => hgint x)]
                  apply integral_mono ((hPint (fun A => ∫ w, Single.wt w (U A w) ∂Measure.pi (fun x => (D x).wLaw))).sub (hPint P))
                    (integrable_finsetSum _ (fun x _ => hgint x))
                  intro v
                  change (∫ w, Single.wt w (U (copiesAlloc D feas T owner v) w) ∂Measure.pi (fun x => (D x).wLaw)) -
                    P (copiesAlloc D feas T owner v) ≤ _
                  refine le_trans ?_ (Finset.sum_le_sum (fun x _ => hslice v x))
                  rw [← integral_finsetSum _ (fun x _ => hind_int x (T (S v x) x) _ (hUm _))]
                  have hc : P (copiesAlloc D feas T owner v) =
                      ∫ _w, P (copiesAlloc D feas T owner v) ∂Measure.pi (fun x => (D x).wLaw) := by
                    rw [integral_const, probReal_univ, one_smul]
                  rw [hc, ← integral_sub (hwt_dynamic_int _ (hUm _)) (integrable_const _)]
                  apply integral_mono ((hwt_dynamic_int _ (hUm _)).sub (integrable_const _))
                    (integrable_finsetSum _ (fun x _ => hind_int x (T (S v x) x) _ (hUm _)))
                  intro w
                  change Single.wt w (U (copiesAlloc D feas T owner v) w) - P (copiesAlloc D feas T owner v) ≤
                    ∑ x, if x ∈ U (copiesAlloc D feas T owner v) w then w x - T (S v x) x else 0
                  obtain ⟨hd, hfu⟩ := hUf _ w (hstage_feas v n)
                  have hb := hbal _ _ hfu hd (S v) (fun x _ => hSsub v x)
                  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_sub_distrib]
                  unfold Single.wt
                  exact sub_le_sub_left hb _
                rw [hrev]
                linarith
            have hargmax_meas : ∀ (P : (α → ℝ) → Finset α → Prop) (f : (α → ℝ) → Finset α → ℝ),
                (∀ R, Measurable (fun w => P w R)) → (∀ R, Measurable (fun w => f w R)) →
                Measurable (fun w => Inter.argmaxOn (P w) (f w)) := by
              intro P f hP hf
              unfold Inter.argmaxOn
              apply (measurable_of_countable Inter.firstOf).comp
              rw [measurable_finset_iff]
              intro R
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              apply (hP R).and
              apply Measurable.forall
              intro Q
              exact (hP Q).imp (measurable_le.comp ((hf Q).prodMk (hf R)))
            have hB_meas : ∀ (p : ℕ) (M : Fin p → Matroid α), Measurable (Inter.B M) := by
              intro p M
              exact hargmax_meas (fun _ => Inter.IsIndep M) (fun w => Single.wt w)
                (fun _ => measurable_const) hwt_meas
            have hRj_meas : ∀ (p : ℕ) (M : Fin p → Matroid α) (j : Fin p) (A : Finset α),
                Measurable (fun w => Inter.Rj M j A w) := by
              intro p M j A
              apply hargmax_meas
              · intro R
                exact (measurable_of_countable (fun B : Finset α => R ⊆ B \ A ∧
                  (M j).Indep (↑(A ∪ R) : Set α) ∧ (↑B : Set α) ⊆ (M j).closure (↑(A ∪ R) : Set α))).comp
                  (hB_meas p M)
              · exact hwt_meas
            have hRj_int : ∀ (p : ℕ) (M : Fin p → Matroid α) (j : Fin p) (A : Finset α),
                Integrable (fun w => Single.wt w (Inter.Rj M j A w)) (Measure.pi (fun x => (D x).wLaw)) := by
              intro p M j A
              exact hwt_dynamic_int _ (hRj_meas p M j A)
            have hB_opt : ∀ (p : ℕ) (M : Fin p → Matroid α) (w : α → ℝ), Single.wt w (Inter.B M w) = Inter.OPT M w := by
              intro p M w
              apply le_antisymm
              · exact Finset.le_sup' (Single.wt w) (by simp [hIB p M w])
              · apply Finset.sup'_le
                intro S hS
                exact (hargmax (Inter.IsIndep M) (Single.wt w) ⟨∅, fun j => by simp⟩).2 S
                  (Finset.mem_filter.mp hS).2
            have hRj_empty : ∀ (p : ℕ) (M : Fin p → Matroid α) (j : Fin p) (w : α → ℝ),
                (∀ x, 0 ≤ w x) → Single.wt w (Inter.Rj M j ∅ w) = Inter.OPT M w := by
              intro p M j w hw
              let P : Finset α → Prop := fun R => R ⊆ Inter.B M w \ ∅ ∧
                (M j).Indep (↑(∅ ∪ R) : Set α) ∧
                (↑(Inter.B M w) : Set α) ⊆ (M j).closure (↑(∅ ∪ R) : Set α)
              have hP : P (Inter.B M w) := by
                refine ⟨by simp, ?_, ?_⟩
                · simpa using hIB p M w j
                · simpa using (hIB p M w j).isBasis_closure.subset
              have hr := hargmax P (Single.wt w) ⟨Inter.B M w, hP⟩
              rw [← hB_opt p M w]
              apply le_antisymm
              · apply Finset.sum_le_sum_of_subset_of_nonneg
                  (show Inter.Rj M j ∅ w ⊆ Inter.B M w from by simpa only [Inter.Rj, P, Finset.sdiff_empty] using hr.1.1)
                exact fun x _ _ => hw x
              · exact hr.2 _ hP
            have hRj_empty_integral : ∀ (p : ℕ) (M : Fin p → Matroid α) (j : Fin p),
                (∫ w, Single.wt w (Inter.Rj M j ∅ w) ∂Measure.pi (fun x => (D x).wLaw)) =
                  ∫ w, Inter.OPT M w ∂Measure.pi (fun x => (D x).wLaw) := by
              intro p M j
              apply integral_congr_ae
              filter_upwards [hweights] with w hw
              exact hRj_empty p M j w hw
            have hTij_potential : ∀ (p : ℕ) (M : Fin p → Matroid α) (j : Fin p) (a : ℝ)
                (A : Finset α) (x : α),
                Inter.Tij M (fun x => (D x).wLaw) a j A x = (1 / a) *
                ((∫ w, Single.wt w (Inter.Rj M j A w) ∂Measure.pi (fun x => (D x).wLaw)) -
                 (∫ w, Single.wt w (Inter.Rj M j (insert x A) w) ∂Measure.pi (fun x => (D x).wLaw))) := by
              intro p M j a A x
              rw [Inter.Tij, Inter.law, integral_sub (hRj_int p M j A) (hRj_int p M j (insert x A))]
            have hTsum_potential : ∀ (p : ℕ) (M : Fin p → Matroid α) (a : ℝ) (A : Finset α) (x : α),
                Inter.Tsum M (fun x => (D x).wLaw) a A x =
                (1 / a) * (∑ j, ∫ w, Single.wt w (Inter.Rj M j A w) ∂Measure.pi (fun x => (D x).wLaw)) -
                (1 / a) * (∑ j, ∫ w, Single.wt w (Inter.Rj M j (insert x A) w) ∂Measure.pi (fun x => (D x).wLaw)) := by
              intro p M a A x
              unfold Inter.Tsum
              simp_rw [hTij_potential]
              rw [← Finset.mul_sum, Finset.sum_sub_distrib, mul_sub]
            have hwt_nonneg : ∀ (w : α → ℝ), (∀ x, 0 ≤ w x) → ∀ R : Finset α, 0 ≤ Single.wt w R := by
              intro w hw R
              exact Finset.sum_nonneg (fun x _ => hw x)
            have hmem_rem : ∀ (M : Matroid α) (A R : Finset α) (w : α → ℝ), R ∈ Single.remCands M A w ↔
                R ⊆ Single.maxBase M w \ A ∧ M.IsBase (↑(A ∪ R) : Set α) := by
              intro M A R w
              simp [Single.remCands]
            let hh : (Finset α → Prop) → Finset α := fun p => if h : ∃ x, p x then h.choose else ∅
            have hh_meas : Measurable hh := measurable_of_countable hh
            have hmaxBase_meas : ∀ (M : Matroid α), Measurable (fun w => Single.maxBase M w) := by
              intro M
              have he : (fun w => Single.maxBase M w) = fun w => hh (fun S => S ∈ Single.bases M ∧
                  ∀ S' ∈ Single.bases M, Single.wt w S' ≤ Single.wt w S) := by
                funext w
                simp only [hh]
                rw [dif_pos (Finset.exists_max_image (Single.bases M) (Single.wt w) (Single.bases_nonempty M))]
                rfl
              rw [he]
              apply hh_meas.comp
              apply measurable_pi_lambda
              intro S
              apply measurable_const.and
              apply Measurable.forall
              intro S'
              exact measurable_const.imp (measurable_le.comp ((hwt_meas S').prodMk (hwt_meas S)))
            have hRset_meas : ∀ (M : Matroid α) (A : Finset α), Measurable (fun w => Single.Rset M A w) := by
              intro M A
              have he : (fun w => Single.Rset M A w) = fun w => hh (fun S => S ∈ Single.remCands M A w ∧
                  ∀ S' ∈ Single.remCands M A w, Single.wt w S' ≤ Single.wt w S) := by
                funext w
                simp only [hh]
                by_cases hn : (Single.remCands M A w).Nonempty
                · rw [dif_pos (Finset.exists_max_image (Single.remCands M A w) (Single.wt w) hn)]
                  unfold Single.Rset
                  rw [dif_pos hn]
                · rw [dif_neg]
                  · unfold Single.Rset
                    rw [dif_neg hn]
                  · rintro ⟨S, hS, _⟩
                    exact hn ⟨S, hS⟩
              rw [he]
              have hrm : ∀ S : Finset α, Measurable (fun w => S ∈ Single.remCands M A w) := by
                intro S
                simp only [hmem_rem]
                exact (measurable_of_countable (fun B : Finset α => S ⊆ B \ A ∧ M.IsBase (↑(A ∪ S) : Set α))).comp
                  (hmaxBase_meas M)
              apply hh_meas.comp
              apply measurable_pi_lambda
              intro S
              apply (hrm S).and
              apply Measurable.forall
              intro S'
              exact (hrm S').imp (measurable_le.comp ((hwt_meas S').prodMk (hwt_meas S)))
            have hRset_int : ∀ (M : Matroid α) (A : Finset α),
                Integrable (fun w => Single.wt w (Single.Rset M A w)) (Measure.pi (fun x => (D x).wLaw)) := by
              intro M A
              exact hwt_dynamic_int _ (hRset_meas M A)
            have hbase_of : ∀ (M : Matroid α), M.E = Set.univ → ∀ (w : α → ℝ) (A R : Finset α),
                M.Indep (↑(A ∪ R) : Set α) → (↑(Single.maxBase M w) : Set α) ⊆ M.closure (↑(A ∪ R) : Set α) →
                M.IsBase (↑(A ∪ R) : Set α) := by
              intro M hE w A R hI hcl
              apply hI.isBase_of_ground_subset_closure
              rw [← (hbase M w).closure_eq]
              exact M.closure_subset_closure_of_subset_closure hcl
            have hRset_base : ∀ (M : Matroid α), M.E = Set.univ → ∀ (A : Finset α) (w : α → ℝ),
                M.Indep (↑A : Set α) → M.IsBase (↑(A ∪ Single.Rset M A w) : Set α) := by
              intro M hE A w hA
              obtain ⟨G, hG, _⟩ := hgreedy M hE w (Single.maxBase M w)
              obtain ⟨g1, g2, g3⟩ := hG A hA
              have hn : (Single.remCands M A w).Nonempty :=
                ⟨G A, (hmem_rem M A _ w).mpr ⟨g1, hbase_of M hE w A _ g2 g3⟩⟩
              have hm := (Finset.exists_max_image (Single.remCands M A w) (Single.wt w) hn).choose_spec.1
              have he : Single.Rset M A w = (Finset.exists_max_image (Single.remCands M A w) (Single.wt w) hn).choose := by
                unfold Single.Rset
                rw [dif_pos hn]
              rw [he]
              exact ((hmem_rem M A _ w).mp hm).2
            have hsingle_submod : ∀ (M : Matroid α), M.E = Set.univ → ∀ S T : Finset α, M.Indep (↑(S ∪ T) : Set α) →
                (∫ w, Single.wt w (Single.Rset M (S ∪ T) w) ∂Measure.pi (fun x => (D x).wLaw)) +
                (∫ w, Single.wt w (Single.Rset M (S ∩ T) w) ∂Measure.pi (fun x => (D x).wLaw)) ≤
                (∫ w, Single.wt w (Single.Rset M S w) ∂Measure.pi (fun x => (D x).wLaw)) +
                (∫ w, Single.wt w (Single.Rset M T w) ∂Measure.pi (fun x => (D x).wLaw)) := by
              intro M hE S T hI
              rw [← integral_add (hRset_int M _) (hRset_int M _), ← integral_add (hRset_int M _) (hRset_int M _)]
              apply integral_mono_ae ((hRset_int M _).add (hRset_int M _)) ((hRset_int M _).add (hRset_int M _))
              filter_upwards [hweights] with w hw
              exact hwt_submod M hE w hw (Single.maxBase M w) (fun A => Single.Rset M A w)
                (fun A hA => ⟨hRsub M A w, (hRset_base M hE A w hA).indep, fun R hR hI' hcl =>
                  hRmax M A R w ((hmem_rem M A R w).mpr ⟨hR, hbase_of M hE w A R hI' hcl⟩)⟩) S T hI
            have hsingle_final : ∀ (M : Matroid α), M.E = Set.univ →
                IsUnitDemand (fun S => M.Indep (↑S : Set α)) owner →
                Single.OPT M (fun x => (D x).wLaw) ≤ 2 * copiesRevenue D (fun S => M.Indep (↑S : Set α))
                  (Single.kwT M (fun x => (D x).wLaw)) owner := by
              intro M hE hUD
              let Φ : Finset α → ℝ := fun A => ∫ w, Single.wt w (Single.Rset M A w) ∂Measure.pi (fun x => (D x).wLaw)
              have hΦ0 : ∀ A, 0 ≤ Φ A := by
                intro A
                apply integral_nonneg_of_ae
                filter_upwards [hweights] with w hw
                exact hwt_nonneg w hw _
              have hTΦ : ∀ A x, Single.kwT M (fun x => (D x).wLaw) A x = (1 / 2) * (Φ A - Φ (insert x A)) := by
                intro A x
                rw [Single.kwT, integral_sub (hRset_int M A) (hRset_int M (insert x A))]
              obtain ⟨_, h2⟩ := hprophet (fun S => M.Indep (↑S : Set α)) (Single.kwT M (fun x => (D x).wLaw))
                (fun A => (1 / 2) * Φ A) (fun A w => Single.Rset M A w) hUD (by simp)
                (fun S S' hs h => h.subset (by exact_mod_cast hs)) (hkw_nonneg M)
                (by intro A x; rw [hTΦ]; ring) (hRset_meas M)
                (by
                  intro A w hA
                  refine ⟨Finset.disjoint_left.mpr (fun x hx hx' => (Finset.mem_sdiff.mp (hRsub M A w hx')).2 hx), ?_⟩
                  exact (hRset_base M hE A w hA).indep)
                (by
                  intro A W hI hd S hS
                  simp_rw [hTΦ]
                  rw [← Finset.mul_sum]
                  apply mul_le_mul_of_nonneg_left _ (by norm_num)
                  apply hbalance (A ∪ W) Φ _ (fun S _ => hΦ0 S) A W le_rfl hd S hS
                  intro S T hS hT
                  apply hsingle_submod M hE
                  exact hI.subset (by exact_mod_cast Finset.union_subset hS hT))
              have hopt : Single.OPT M (fun x => (D x).wLaw) ≤ Φ ∅ := by
                apply integral_mono_ae (hopt_int M) (hRset_int M ∅)
                filter_upwards [hweights] with w hw
                apply Finset.sup'_le
                intro S hS
                have hSI : M.Indep (↑S : Set α) := by simpa [Single.indepSets] using hS
                obtain ⟨B, hB, hSB⟩ := hSI.exists_isBase_superset
                have hBf : (↑(Set.toFinite B).toFinset : Set α) = B := by simp
                have h3 : Single.wt w S ≤ Single.wt w (Set.toFinite B).toFinset := by
                  apply Finset.sum_le_sum_of_subset_of_nonneg
                  · intro x hx
                    rw [Set.Finite.mem_toFinset]
                    exact hSB hx
                  · exact fun x _ _ => hw x
                have h4 : Single.wt w (Set.toFinite B).toFinset ≤ Single.wt w (Single.maxBase M w) := by
                  apply (Finset.exists_max_image (Single.bases M) (Single.wt w)
                    (Single.bases_nonempty M)).choose_spec.2
                  simp [Single.bases, hB]
                have h5 : Single.wt w (Single.maxBase M w) ≤ Single.wt w (Single.Rset M ∅ w) := by
                  apply hRmax
                  rw [hmem_rem]
                  exact ⟨by simp, by simpa using hbase M w⟩
                exact h3.trans (h4.trans h5)
              have h6 : (∫ v, (∫ w, Single.wt w (Single.Rset M (copiesAlloc D (fun S => M.Indep (↑S : Set α))
                  (Single.kwT M (fun x => (D x).wLaw)) owner v) w) ∂Measure.pi (fun x => (D x).wLaw)) ∂prior D) =
                  2 * ∫ v, (1 / 2) * Φ (copiesAlloc D (fun S => M.Indep (↑S : Set α))
                  (Single.kwT M (fun x => (D x).wLaw)) owner v) ∂prior D := by
                rw [integral_const_mul]
                ring
              rw [h6] at h2
              linarith
            have hRj_P : ∀ (p : ℕ) (M : Fin p → Matroid α), (∀ j, (M j).E = Set.univ) → ∀ (j : Fin p) (A : Finset α) (w : α → ℝ),
                (M j).Indep (↑A : Set α) →
                (Inter.Rj M j A w ⊆ Inter.B M w \ A ∧ (M j).Indep (↑(A ∪ Inter.Rj M j A w) : Set α) ∧
                  ∀ R : Finset α, R ⊆ Inter.B M w \ A → (M j).Indep (↑(A ∪ R) : Set α) →
                    (↑(Inter.B M w) : Set α) ⊆ (M j).closure (↑(A ∪ R) : Set α) →
                    Single.wt w R ≤ Single.wt w (Inter.Rj M j A w)) := by
              intro p M hE j A w hA
              obtain ⟨G, hG, _⟩ := hgreedy (M j) (hE j) w (Inter.B M w)
              have h := hargmax (fun R => R ⊆ Inter.B M w \ A ∧ (M j).Indep (↑(A ∪ R) : Set α) ∧
                (↑(Inter.B M w) : Set α) ⊆ (M j).closure (↑(A ∪ R) : Set α)) (Single.wt w) ⟨G A, hG A hA⟩
              exact ⟨h.1.1, h.1.2.1, fun R h1 h2 h3 => h.2 R ⟨h1, h2, h3⟩⟩
            have hRj_sub : ∀ (p : ℕ) (M : Fin p → Matroid α) (j : Fin p) (A : Finset α) (w : α → ℝ),
                Inter.Rj M j A w ⊆ Inter.B M w \ A := by
              intro p M j A w
              by_cases hex : ∃ R : Finset α, R ⊆ Inter.B M w \ A ∧ (M j).Indep (↑(A ∪ R) : Set α) ∧
                (↑(Inter.B M w) : Set α) ⊆ (M j).closure (↑(A ∪ R) : Set α)
              · exact (hargmax (fun R => R ⊆ Inter.B M w \ A ∧ (M j).Indep (↑(A ∪ R) : Set α) ∧
                  (↑(Inter.B M w) : Set α) ⊆ (M j).closure (↑(A ∪ R) : Set α)) (Single.wt w) hex).1.1
              · have : Inter.Rj M j A w = ∅ := hargmax_empty _ _ hex
                rw [this]
                exact Finset.empty_subset _
            have hinter_submod : ∀ (p : ℕ) (M : Fin p → Matroid α), (∀ j, (M j).E = Set.univ) → ∀ (j : Fin p),
                ∀ S T : Finset α, (M j).Indep (↑(S ∪ T) : Set α) →
                (∫ w, Single.wt w (Inter.Rj M j (S ∪ T) w) ∂Measure.pi (fun x => (D x).wLaw)) +
                (∫ w, Single.wt w (Inter.Rj M j (S ∩ T) w) ∂Measure.pi (fun x => (D x).wLaw)) ≤
                (∫ w, Single.wt w (Inter.Rj M j S w) ∂Measure.pi (fun x => (D x).wLaw)) +
                (∫ w, Single.wt w (Inter.Rj M j T w) ∂Measure.pi (fun x => (D x).wLaw)) := by
              intro p M hE j S T hI
              rw [← integral_add (hRj_int p M j _) (hRj_int p M j _), ← integral_add (hRj_int p M j _) (hRj_int p M j _)]
              apply integral_mono_ae ((hRj_int p M j _).add (hRj_int p M j _)) ((hRj_int p M j _).add (hRj_int p M j _))
              filter_upwards [hweights] with w hw
              exact hwt_submod (M j) (hE j) w hw (Inter.B M w) (fun A => Inter.Rj M j A w)
                (fun A hA => hRj_P p M hE j A w hA) S T hI
            have hRint_meas : ∀ (p : ℕ) (M : Fin p → Matroid α) (A : Finset α), Measurable (fun w => Inter.Rint M A w) := by
              intro p M A
              rw [measurable_finset_iff]
              intro x
              simp only [Inter.Rint, Finset.mem_filter, Finset.mem_univ, true_and]
              apply Measurable.forall
              intro j
              exact (measurable_finset_mem x).comp (hRj_meas p M j A)
            have hRint_lower : ∀ (p : ℕ) (M : Fin p → Matroid α), 0 < p → ∀ (A : Finset α) (w : α → ℝ), (∀ x, 0 ≤ w x) →
                Single.wt w (Inter.B M w) - ∑ j, (Single.wt w (Inter.B M w) - Single.wt w (Inter.Rj M j A w)) ≤
                  Single.wt w (Inter.Rint M A w) := by
              intro p M hp A w hw
              have hsub : ∀ R : Finset α, R ⊆ Inter.B M w →
                  Single.wt w R = ∑ x ∈ Inter.B M w, if x ∈ R then w x else 0 := by
                intro R hR
                rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hR]
                rfl
              have hRj : ∀ j, Inter.Rj M j A w ⊆ Inter.B M w := fun j => (hRj_sub p M j A w).trans Finset.sdiff_subset
              have hRint : Inter.Rint M A w ⊆ Inter.B M w := by
                intro x hx
                exact hRj ⟨0, hp⟩ ((Finset.mem_filter.mp hx).2 ⟨0, hp⟩)
              have he : (∑ j, (Single.wt w (Inter.B M w) - Single.wt w (Inter.Rj M j A w))) =
                  ∑ x ∈ Inter.B M w, ∑ j, (w x - if x ∈ Inter.Rj M j A w then w x else 0) := by
                rw [Finset.sum_comm]
                apply Finset.sum_congr rfl
                intro j _
                rw [hsub _ (hRj j), Finset.sum_sub_distrib]
                rfl
              rw [he, hsub _ hRint]
              have : Single.wt w (Inter.B M w) = ∑ x ∈ Inter.B M w, w x := rfl
              rw [this, ← Finset.sum_sub_distrib]
              apply Finset.sum_le_sum
              intro x hx
              have hterm : ∀ j, 0 ≤ (w x - if x ∈ Inter.Rj M j A w then w x else 0) := by
                intro j
                split_ifs
                · simp
                · simpa using hw x
              by_cases hxR : x ∈ Inter.Rint M A w
              · rw [if_pos hxR]
                have := Finset.sum_nonneg (fun j (_ : j ∈ Finset.univ) => hterm j)
                linarith
              · rw [if_neg hxR]
                have hex : ∃ j, x ∉ Inter.Rj M j A w := by
                  by_contra hn
                  push Not at hn
                  exact hxR (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩)
                obtain ⟨j, hj⟩ := hex
                have := Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) => hterm j) (Finset.mem_univ j)
                rw [if_neg hj] at this
                linarith
            have hinter_final : ∀ (p : ℕ) (M : Fin p → Matroid α), 0 < p → (∀ j, (M j).E = Set.univ) →
                IsUnitDemand (Inter.IsIndep M) owner →
                (∫ w, Inter.OPT M w ∂Measure.pi (fun x => (D x).wLaw)) ≤ (4 * (p : ℝ) - 2) *
                  copiesRevenue D (Inter.IsIndep M) (Inter.Tsum M (fun x => (D x).wLaw) (2 * p)) owner := by
              intro p M hp hE hUD
              have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
              have hp0 : (p : ℝ) ≠ 0 := by positivity
              let Φ : Fin p → Finset α → ℝ := fun j A =>
                ∫ w, Single.wt w (Inter.Rj M j A w) ∂Measure.pi (fun x => (D x).wLaw)
              let P : Finset α → ℝ := fun A => (1 / (2 * (p : ℝ))) * ∑ j, Φ j A
              have hΦ0 : ∀ j A, 0 ≤ Φ j A := by
                intro j A
                apply integral_nonneg_of_ae
                filter_upwards [hweights] with w hw
                exact hwt_nonneg w hw _
              have hTP : ∀ A x, Inter.Tsum M (fun x => (D x).wLaw) (2 * p) A x = P A - P (insert x A) := by
                intro A x
                exact hTsum_potential p M (2 * p) A x
              have hTS : ∀ A x, Inter.Tsum M (fun x => (D x).wLaw) (2 * p) A x =
                  (1 / (2 * (p : ℝ))) * ∑ j, (Φ j A - Φ j (insert x A)) := by
                intro A x
                rw [hTP, Finset.sum_sub_distrib]
                simp only [P]
                ring
              have hpr := hprophet (Inter.IsIndep M) (Inter.Tsum M (fun x => (D x).wLaw) (2 * p))
                P (fun A w => Inter.Rint M A w) hUD (fun j => by simp)
                (fun S S' hs h j => (h j).subset (by exact_mod_cast hs)) (hTsum_nonneg p M hp)
                hTP (hRint_meas p M)
                (by
                  intro A w hA
                  refine ⟨Finset.disjoint_left.mpr (fun x hx hx' => ?_), ?_⟩
                  · exact (Finset.mem_sdiff.mp (hRj_sub p M ⟨0, hp⟩ A w ((Finset.mem_filter.mp hx').2 ⟨0, hp⟩))).2 hx
                  · intro j
                    apply (hRj_P p M hE j A w (hA j)).2.1.subset
                    have : A ∪ Inter.Rint M A w ⊆ A ∪ Inter.Rj M j A w := by
                      apply Finset.union_subset_union_right
                      intro x hx
                      exact (Finset.mem_filter.mp hx).2 j
                    exact_mod_cast this)
                (by
                  intro A W hI hd S hS
                  simp_rw [hTS]
                  rw [← Finset.mul_sum, Finset.sum_comm]
                  apply mul_le_mul_of_nonneg_left _ (by positivity)
                  apply Finset.sum_le_sum
                  intro j _
                  apply hbalance (A ∪ W) (Φ j) _ (fun S _ => hΦ0 j S) A W le_rfl hd S hS
                  intro S T hS hT
                  apply hinter_submod p M hE j
                  exact (hI j).subset (by exact_mod_cast Finset.union_subset hS hT))
              obtain ⟨h1, h2⟩ := hpr
              set O := ∫ w, Inter.OPT M w ∂Measure.pi (fun x => (D x).wLaw) with hO
              set R := copiesRevenue D (Inter.IsIndep M) (Inter.Tsum M (fun x => (D x).wLaw) (2 * p)) owner with hR
              have hP0 : P ∅ = O / 2 := by
                simp only [P, Φ, hRj_empty_integral]
                simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                rw [← hO]
                field_simp
              have hsumP : ∀ A, (∑ j, Φ j A) = 2 * p * P A := by
                intro A
                simp only [P]
                field_simp
              have hψ : ∀ A : Finset α, (1 - (p : ℝ)) * O + 2 * p * P A ≤
                  ∫ w, Single.wt w (Inter.Rint M A w) ∂Measure.pi (fun x => (D x).wLaw) := by
                intro A
                have hBi : Integrable (fun w => Single.wt w (Inter.B M w)) (Measure.pi (fun x => (D x).wLaw)) :=
                  hwt_dynamic_int _ (hB_meas p M)
                have hBO : (∫ w, Single.wt w (Inter.B M w) ∂Measure.pi (fun x => (D x).wLaw)) = O := by
                  rw [hO]
                  simp_rw [hB_opt]
                have hsi : Integrable (fun w => ∑ j, (Single.wt w (Inter.B M w) - Single.wt w (Inter.Rj M j A w)))
                    (Measure.pi (fun x => (D x).wLaw)) :=
                  integrable_finsetSum _ (fun j _ => hBi.sub (hRj_int p M j A))
                have h3 : (∫ w, (Single.wt w (Inter.B M w) -
                    ∑ j, (Single.wt w (Inter.B M w) - Single.wt w (Inter.Rj M j A w))) ∂Measure.pi (fun x => (D x).wLaw)) ≤
                    ∫ w, Single.wt w (Inter.Rint M A w) ∂Measure.pi (fun x => (D x).wLaw) := by
                  apply integral_mono_ae (hBi.sub hsi) (hwt_dynamic_int _ (hRint_meas p M A))
                  filter_upwards [hweights] with w hw
                  exact hRint_lower p M hp A w hw
                refine le_trans (le_of_eq ?_) h3
                have hbi : ∀ j : Fin p, Integrable (fun w => Single.wt w (Inter.B M w) - Single.wt w (Inter.Rj M j A w))
                    (Measure.pi (fun x => (D x).wLaw)) := fun j => hBi.sub (hRj_int p M j A)
                rw [integral_sub hBi hsi, integral_finsetSum _ (fun j _ => hbi j)]
                have h4 : ∀ j : Fin p, (∫ w, (Single.wt w (Inter.B M w) - Single.wt w (Inter.Rj M j A w))
                    ∂Measure.pi (fun x => (D x).wLaw)) = O - Φ j A := by
                  intro j
                  rw [integral_sub hBi (hRj_int p M j A), hBO]
                simp_rw [h4]
                rw [Finset.sum_sub_distrib, hsumP, hBO]
                simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                ring
              have hfi : ∀ f : Finset α → ℝ, Integrable (fun v => f (copiesAlloc D (Inter.IsIndep M)
                  (Inter.Tsum M (fun x => (D x).wLaw) (2 * p)) owner v)) (prior D) := by
                intro f
                exact hfinite_state_int (fun q => f q.1) (fun v => (copiesStage D (Inter.IsIndep M)
                  (Inter.Tsum M (fun x => (D x).wLaw) (2 * p)) owner v n, none))
                  ((hcopies_stage_meas _ _ n).prodMk measurable_const)
              set EP := ∫ v, P (copiesAlloc D (Inter.IsIndep M) (Inter.Tsum M (fun x => (D x).wLaw) (2 * p)) owner v) ∂prior D with hEP
              have hE2 : (1 - (p : ℝ)) * O + 2 * p * EP ≤
                  ∫ v, (∫ w, Single.wt w (Inter.Rint M (copiesAlloc D (Inter.IsIndep M)
                    (Inter.Tsum M (fun x => (D x).wLaw) (2 * p)) owner v) w) ∂Measure.pi (fun x => (D x).wLaw)) ∂prior D := by
                have h5 := integral_mono (μ := prior D) (hfi (fun A => (1 - (p : ℝ)) * O + 2 * p * P A))
                  (hfi (fun A => ∫ w, Single.wt w (Inter.Rint M A w) ∂Measure.pi (fun x => (D x).wLaw)))
                  (fun v => hψ _)
                refine le_trans (le_of_eq ?_) h5
                rw [integral_add (integrable_const _) ((hfi P).const_mul _), integral_const, probReal_univ, one_smul,
                  integral_const_mul]
              rw [hP0] at h1 h2
              have h7 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 2 * p - 2 by linarith)
              nlinarith [h7, h2, hE2]
            constructor
            · intro M hE hUD
              refine ⟨htruthful _ _ (by simpa using M.empty_indep), ?_⟩
              intro A hA
              have hR0 := hrev_nonneg (fun S => M.Indep (↑S : Set α)) _ (hkw_nonneg M)
              by_cases hRA : A.revenue D ≤ 0
              · exact hRA.trans (mul_nonneg (by norm_num) hR0)
              have hRApos : 0 < A.revenue D := lt_of_not_ge hRA
              have hb := (hbenchmark_virtual _ hUD A hA).trans (hsingle_alloc_virtual_le M A hA)
              apply hb.trans
              apply le_trans ?_ (mul_le_mul_of_nonneg_left (hcopies_le_M _ _) (by norm_num : (0 : ℝ) ≤ 2))
              rw [hOPT_prior_eq]
              exact hsingle_final M hE hUD
            · intro p M hp hE hUD
              refine ⟨htruthful _ _ (fun j => by simpa using (M j).empty_indep), ?_⟩
              intro A hA
              have hR0 := hrev_nonneg (Inter.IsIndep M) _ (hTsum_nonneg p M hp)
              have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (show 1 ≤ p from hp)
              have hfac : 0 ≤ 4 * (p : ℝ) - 2 := by linarith
              by_cases hRA : A.revenue D ≤ 0
              · exact hRA.trans (mul_nonneg hfac hR0)
              have hRApos : 0 < A.revenue D := lt_of_not_ge hRA
              have hb := (hbenchmark_virtual _ hUD A hA).trans (hinter_alloc_virtual_le p M A hA)
              apply hb.trans
              apply le_trans ?_ (mul_le_mul_of_nonneg_left (hcopies_le_M _ _) hfac)
              rw [hInterOPT_prior_eq]
              exact hinter_final p M hp hE hUD
