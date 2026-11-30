-- Prove2me | solution 1 for NegativeDP.EssFinite.Supplement.theorem82
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:20:40.185182+00:00
-- url     : https://prove2.me/submissions/2d191f96-e156-4aad-b5d9-b10419349f40

import Mathlib
import Definitions.hex_04.hex_f9.Def_DiscountedDP_Stationary_Model
import Definitions.hex_6d.hex_4d.Def_DiscountedDP_Stationary_Return
import Definitions.hex_8f.hex_c7.Def_DiscountedDP_Stationary_Operators
import Definitions.hex_65.hex_fd.Def_NegativeDP_EssFinite_Supplement_Model
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
open DiscountedDP.Stationary (Hist Plan MarkovPlan Problem I T Ta U optReturn IsOptimal IsBM supNorm stationary IsGenerated IsGeneratedPlan)

open NegativeDP
open NegativeDP.EssFinite
open NegativeDP.EssFinite.Supplement

variable {S A : Type*} [MeasurableSpace S] [StandardBorelSpace S] [Nonempty S]
  [MeasurableSpace A] [StandardBorelSpace A] [Nonempty A]

/-- Theorem 8.2 (pp. 885–886), discounted case (first conjunct) and positive bounded case
(second conjunct): `v*(s) = supₐ Tₐv*(s)` for all `s`; in the discounted case `v*` is the unique
bounded solution, and in the positive bounded case `v*` is the smallest non-negative solution.
Competing solutions `w` are only required to have every integral `Tₐw(s)` defined (as the proof
on p. 886 says), not to be Borel. In case D measurability is required of the actual integrand,
so at `β = 0` no measurability of `w` is required. In case P the comparison `Tₐw` of a non-negative `w` is a
lower Lebesgue integral in `[0, ∞]`. The negative case is the published
`NegativeDP.OptEq.theorem82`. -/
theorem solution :
    (∀ P : Problem S A,
      (∀ s, optReturn P s = ⨆ a : A, Ta P a (optReturn P) s) ∧
      ∀ w : S → ℝ, (∃ C : ℝ, ∀ s, |w s| ≤ C) →
        (∀ s a, AEStronglyMeasurable (fun t => P.r (s, a, t) + P.β * w t) (P.q (s, a))) →
        (∀ s, w s = ⨆ a : A, Ta P a w s) → w = optReturn P) ∧
    (∀ P : Pos.Problem S A,
      (∀ s, Pos.optReturn P s = ⨆ a : A, Pos.Ta P a (Pos.optReturn P) s) ∧
      ∀ w : S → ℝ, (∀ s, 0 ≤ w s) → (∀ s a, AEMeasurable w (P.q (s, a))) →
        (∀ s, ENNReal.ofReal (w s) =
          ⨆ a : A, ∫⁻ t, ENNReal.ofReal (P.r (s, a, t) + w t) ∂P.q (s, a)) →
        ∀ s, Pos.optReturn P s ≤ w s) := by
          set_option maxHeartbeats 10000000 in
          exact (by
            classical
            letI (n : ℕ) : StandardBorelSpace (Hist S A n) :=
              inferInstanceAs (StandardBorelSpace ((Fin n → S × A) × S))
            letI (n : ℕ) : Nonempty (Hist S A n) :=
              inferInstanceAs (Nonempty ((Fin n → S × A) × S))
            letI (n : ℕ) : MeasurableSingletonClass (Hist S A n) :=
              inferInstanceAs (MeasurableSingletonClass ((Fin n → S × A) × S))
            have huni : ∀ (X : Type _) [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X],
                ∃ K : Kernel (ℚ → ℝ) X, IsMarkovKernel K ∧
                  ∀ (μ : Measure X), IsProbabilityMeasure μ → ∃ z, K z = μ := by
              intro X mX hX hXN
              obtain ⟨e, he⟩ := MeasureTheory.exists_measurableEmbedding_real X
              let F := stieltjesOfMeasurableRat (id : (ℚ → ℝ) → (ℚ → ℝ)) measurable_id
              let M : Kernel (ℚ → ℝ) ℝ := ⟨fun z => (F z).measure,
                measurable_measure_stieltjesOfMeasurableRat measurable_id⟩
              have hM : IsMarkovKernel M := ⟨fun z =>
                instIsProbabilityMeasure_stieltjesOfMeasurableRat measurable_id z⟩
              letI : IsMarkovKernel M := hM
              let K : Kernel (ℚ → ℝ) X := M.map he.invFun
              refine ⟨K, Kernel.IsMarkovKernel.map M he.measurable_invFun, ?_⟩
              intro μ hμ
              letI : IsProbabilityMeasure μ := hμ
              let ν := μ.map e
              have hν : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map he.measurable.aemeasurable
              letI : IsProbabilityMeasure ν := hν
              let z : ℚ → ℝ := fun q => cdf ν q
              have hrat : IsRatStieltjesPoint (id : (ℚ → ℝ) → (ℚ → ℝ)) z := by
                constructor
                · exact (monotone_cdf ν).comp (fun a b hab => Rat.cast_le.mpr hab)
                · apply (tendsto_cdf_atTop ν).comp
                  apply tendsto_atTop_atTop.mpr
                  intro b
                  obtain ⟨q, hq⟩ := exists_rat_gt b
                  exact ⟨q, fun r hr => hq.le.trans (Rat.cast_le.mpr hr)⟩
                · apply (tendsto_cdf_atBot ν).comp
                  apply tendsto_atBot_atBot.mpr
                  intro b
                  obtain ⟨q, hq⟩ := exists_rat_lt b
                  exact ⟨q, fun r hr => (Rat.cast_le.mpr hr).trans hq.le⟩
                · intro t
                  let e : Set.Ioi t ≃ {r : ℚ // (t : ℝ) < (r : ℝ)} :=
                    Equiv.subtypeEquivRight (fun r => (Rat.cast_lt (K := ℝ)).symm)
                  have hh := (cdf ν).iInf_rat_gt_eq (t : ℝ)
                  rw [← e.iInf_comp] at hh
                  exact hh
              have hFq : ∀ q : ℚ, F z q = cdf ν q := by
                intro q
                dsimp only [F]
                rw [stieltjesOfMeasurableRat_eq, toRatCDF_of_isRatStieltjesPoint hrat]
                rfl
              have hF : F z = cdf ν := by
                ext x
                rw [← (F z).iInf_rat_gt_eq x, ← (cdf ν).iInf_rat_gt_eq x]
                simp_rw [hFq]
              refine ⟨z, ?_⟩
              change (M.map he.invFun) z = μ
              rw [Kernel.map_apply _ he.measurable_invFun]
              change ((F z).measure).map he.invFun = μ
              rw [hF, measure_cdf, Measure.map_map he.measurable_invFun he.measurable]
              have hh : he.invFun ∘ e = id := funext he.leftInverse_invFun
              rw [hh, Measure.map_id]
            have hsection : ∀ (f : (ℕ → ℕ) → S),
                ∀ (τ : TopologicalSpace S), @PolishSpace S τ → @BorelSpace S τ _ →
                @Continuous _ _ _ τ f → ∀ (μ : Measure S), IsFiniteMeasure μ →
                ∃ g : S → (ℕ → ℕ), Measurable g ∧
                  (∀ᵐ x ∂μ, x ∈ toMeasurable μ (Set.range f) → f (g x) = x) := by
              intro f τ hτ hB hf μ hμ
              letI : TopologicalSpace S := τ
              letI : PolishSpace S := hτ
              letI : BorelSpace S := hB
              letI : IsFiniteMeasure μ := hμ
              letI : MeasurableSpace (List ℕ) := ⊤
              let cyl : List ℕ → Set (ℕ → ℕ) := fun l =>
                {b | ∀ i : Fin l.length, b i = l[i]}
              let E : List ℕ → Set S := fun l => f '' cyl l
              let B : List ℕ → Set S := fun l => toMeasurable μ (E l) ∩ closure (E l)
              have hBm : ∀ l, MeasurableSet (B l) := fun l =>
                (measurableSet_toMeasurable μ (E l)).inter isClosed_closure.measurableSet
              have hEB : ∀ l, E l ⊆ B l := fun l x hx =>
                ⟨subset_toMeasurable μ (E l) hx, subset_closure hx⟩
              have hsplit : ∀ l, E l = ⋃ k : ℕ, E (l.concat k) := by
                intro l
                ext x
                simp only [E, Set.mem_image, Set.mem_iUnion]
                constructor
                · rintro ⟨b, hb, rfl⟩
                  refine ⟨b l.length, b, ?_, rfl⟩
                  intro i
                  by_cases hi : (i : ℕ) < l.length
                  · simpa [List.concat_eq_append, hi] using hb ⟨i, hi⟩
                  · have hi' : (i : ℕ) = l.length := by simpa using (show (i : ℕ) ≤ l.length from Nat.le_of_lt_succ (by simpa using i.isLt)).antisymm (Nat.le_of_not_gt hi)
                    simp [List.concat_eq_append, hi, hi']
                · rintro ⟨k, b, hb, rfl⟩
                  refine ⟨b, ?_, rfl⟩
                  intro i
                  simpa [List.concat_eq_append, i.isLt] using hb ⟨i, by simpa using Nat.lt_succ_of_lt i.isLt⟩
              have hbad : ∀ l, μ (B l \ ⋃ k : ℕ, B (l.concat k)) = 0 := by
                intro l
                let D := ⋃ k : ℕ, B (l.concat k)
                have hD : MeasurableSet D := MeasurableSet.iUnion fun k => hBm _
                have hED : E l ⊆ D := by
                  rw [hsplit]
                  exact Set.iUnion_mono fun k => hEB _
                apply measure_mono_null (show B l \ D ⊆ toMeasurable μ (E l) ∩ Dᶜ from fun x hx => ⟨hx.1.1, hx.2⟩)
                rw [Measure.measure_toMeasurable_inter hD.compl (measure_ne_top μ (E l))]
                have : E l ∩ Dᶜ = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hx => hx.2 (hED hx.1)
                rw [this, measure_empty]
              let choose : List ℕ → S → ℕ := fun l x => Nat.find
                (show ∃ k : ℕ, x ∈ B (l.concat k) ∨ ¬ ∃ j : ℕ, x ∈ B (l.concat j) from by
                  by_cases h : ∃ j : ℕ, x ∈ B (l.concat j)
                  · exact ⟨h.choose, Or.inl h.choose_spec⟩
                  · exact ⟨0, Or.inr h⟩)
              have hchoose : ∀ l, Measurable (choose l) := by
                intro l
                apply measurable_find
                intro k
                have hm : MeasurableSet {x | ∃ j : ℕ, x ∈ B (l.concat j)} := by
                  convert MeasurableSet.iUnion (fun j => hBm (l.concat j)) using 1
                  ext x
                  simp
                exact (hBm _).union hm.compl
              have hchoose_mem : ∀ (l : List ℕ) (x : S), (∃ j : ℕ, x ∈ B (l.concat j)) → x ∈ B (l.concat (choose l x)) := by
                intro l x hx
                change x ∈ B (l.concat (Nat.find _))
                exact (Nat.find_spec (show ∃ k : ℕ, x ∈ B (l.concat k) ∨ ¬ ∃ j : ℕ, x ∈ B (l.concat j) from
                  ⟨hx.choose, Or.inl hx.choose_spec⟩)).resolve_right (not_not.mpr hx)
              clear_value choose
              let pref : ℕ → S → List ℕ := Nat.rec (fun _ => [])
                (fun _ prev x => (prev x).concat (choose (prev x) x))
              have hprefm : ∀ n, Measurable (pref n) := by
                intro n
                induction n with
                | zero => exact measurable_const
                | succ n ih =>
                  have hc : Measurable (fun p : List ℕ × S => choose p.1 p.2) :=
                    measurable_from_prod_countable_right hchoose
                  exact (measurable_of_countable (fun p : List ℕ × ℕ => p.1.concat p.2)).comp
                    (ih.prodMk (hc.comp (ih.prodMk measurable_id)))
              let g : S → ℕ → ℕ := fun x n => choose (pref n x) x
              have hgm : Measurable g := by
                apply measurable_pi_lambda
                intro n
                have hc : Measurable (fun p : List ℕ × S => choose p.1 p.2) :=
                  measurable_from_prod_countable_right hchoose
                change Measurable (fun x => choose (pref n x) x)
                exact hc.comp ((hprefm n).prodMk measurable_id)
              have hplen : ∀ n x, (pref n x).length = n := by
                intro n x
                induction n with
                | zero => rfl
                | succ n ih =>
                  change ((pref n x).concat (choose (pref n x) x)).length = n + 1
                  rw [List.length_concat, ih]
              have hpg : ∀ n x (i : ℕ) (hi : i < (pref n x).length), (pref n x)[i] = g x i := by
                intro n
                induction n with
                | zero => intro x i hi; simp [pref] at hi
                | succ n ih =>
                  intro x i hil
                  by_cases hi : i < (pref n x).length
                  · change ((pref n x).concat (choose (pref n x) x))[i] = g x i
                    simpa only [List.concat_eq_append, List.getElem_append_left hi] using ih x i hi
                  · have hie : i = (pref n x).length := by
                      have hil' : i < (pref n x).length + 1 := by
                        simpa only [pref, Nat.rec_add_one, List.length_concat] using hil
                      omega
                    change ((pref n x).concat (choose (pref n x) x))[i] = g x i
                    have hh : ((pref n x).concat (choose (pref n x) x))[i] = choose (pref n x) x := by
                      simp only [List.concat_eq_append, List.getElem_append, hi, ↓reduceDIte, hie, Nat.sub_self,
                        List.getElem_cons_zero, Nat.lt_irrefl, ↓reduceDIte]
                    apply hh.trans
                    rw [hie, hplen]
              have hgood : ∀ᵐ x ∂μ, ∀ l, x ∈ B l → ∃ k : ℕ, x ∈ B (l.concat k) := by
                apply ae_all_iff.mpr
                intro l
                have hn : ∀ᵐ x ∂μ, x ∉ B l \ ⋃ k : ℕ, B (l.concat k) := by
                  rw [ae_iff]
                  convert hbad l using 1
                  congr 1
                  ext x
                  simp
                filter_upwards [hn] with x hx
                simpa only [Set.mem_sdiff, Set.mem_iUnion, not_and, not_not] using hx
              have hrootae : ∀ᵐ x ∂μ, x ∈ toMeasurable μ (Set.range f) → x ∈ B [] := by
                have he : E [] = Set.range f := by simp [E, cyl]
                have hh := Measure.measure_toMeasurable_inter
                  (isClosed_closure.measurableSet.compl : MeasurableSet (closure (Set.range f))ᶜ)
                  (measure_ne_top μ (Set.range f))
                have he' : Set.range f ∩ (closure (Set.range f))ᶜ = ∅ :=
                  Set.eq_empty_iff_forall_notMem.mpr fun x hx => hx.2 (subset_closure hx.1)
                rw [he', measure_empty] at hh
                have hn : ∀ᵐ x ∂μ, x ∉ toMeasurable μ (Set.range f) ∩ (closure (Set.range f))ᶜ := by
                  rw [ae_iff]
                  convert hh using 1
                  congr 1
                  ext x
                  simp
                filter_upwards [hn] with x hx hxr
                exact ⟨by simpa [B, he] using hxr, by
                  have : x ∈ closure (Set.range f) := by
                    by_contra hn
                    exact hx ⟨hxr, hn⟩
                  simpa [he] using this⟩
              refine ⟨g, hgm, ?_⟩
              filter_upwards [hgood, hrootae] with x hx hxr hxroot
              have hroot : x ∈ B [] := hxr hxroot
              have hpB : ∀ n, x ∈ B (pref n x) := by
                intro n
                induction n with
                | zero => exact hroot
                | succ n ih => exact hchoose_mem _ _ (hx _ ih)
              have hcy : ∀ n, cyl (pref n x) = PiNat.cylinder (g x) n := by
                intro n
                ext b
                constructor
                · intro hb i hi
                  have hii : i < (pref n x).length := by simpa [hplen] using hi
                  exact (hb ⟨i, hii⟩).trans (hpg n x i hii)
                · intro hb i
                  exact (hb i (by simpa [hplen] using i.isLt)).trans (hpg n x i i.isLt).symm
              have hxcl : ∀ n, x ∈ closure (f '' PiNat.cylinder (g x) n) := by
                intro n
                simpa only [E, hcy] using (hpB n).2
              by_contra hne
              obtain ⟨V, hVn, hVc, hVs⟩ := exists_mem_nhds_isClosed_subset
                (isClosed_singleton.isOpen_compl.mem_nhds (show f (g x) ∈ ({x} : Set S)ᶜ from hne))
              have hpre : f ⁻¹' V ∈ 𝓝 (g x) := hf.continuousAt.preimage_mem_nhds hVn
              obtain ⟨W, ⟨b, n, rfl⟩, hxW, hWV⟩ :=
                (PiNat.isTopologicalBasis_cylinders (fun _ => ℕ)).mem_nhds_iff.mp hpre
              have hWeq : PiNat.cylinder b n = PiNat.cylinder (g x) n :=
                (PiNat.mem_cylinder_iff_eq.mp hxW).symm
              rw [hWeq] at hWV
              have hsub : f '' PiNat.cylinder (g x) n ⊆ V := Set.image_subset_iff.mpr hWV
              exact hVs ((closure_minimal hsub hVc) (hxcl n)) rfl
            let Z := ℕ → ℚ → ℝ
            have hsel : ∀ (R : Set (S × Z)), MeasurableSet R →
                ∀ (μ : Measure S), IsFiniteMeasure μ →
                ∃ g : S → Z, Measurable g ∧
                  ∀ᵐ s ∂μ, s ∈ toMeasurable μ (Prod.fst '' R) → (s, g s) ∈ R := by
              intro R hR μ hμ
              letI := upgradeStandardBorel S
              have hA := hR.analyticSet
              rw [AnalyticSet] at hA
              rcases hA with rfl | ⟨f, hf, hfr⟩
              · refine ⟨fun _ _ _ => 0, measurable_const, ?_⟩
                have hn : ∀ᵐ s ∂μ, s ∉ toMeasurable μ (Prod.fst '' (∅ : Set (S × Z))) := by
                  rw [ae_iff]
                  simpa only [not_not, Set.setOf_mem_eq, measure_toMeasurable, Set.image_empty, measure_empty]
                filter_upwards [hn] with s hs hmem
                exact False.elim (hs hmem)
              · have hrange : Set.range (fun b => (f b).1) = Prod.fst '' R := by
                  change Set.range (Prod.fst ∘ f) = Prod.fst '' R
                  rw [Set.range_comp, hfr]
                obtain ⟨b, hbm, hb⟩ := hsection (fun b => (f b).1) inferInstance inferInstance
                  inferInstance (continuous_fst.comp hf) μ hμ
                refine ⟨fun s => (f (b s)).2, (continuous_snd.comp hf).measurable.comp hbm, ?_⟩
                filter_upwards [hb] with s hs hsR
                have hs' : (f (b s)).1 = s := hs (by simpa only [hrange] using hsR)
                have hh : f (b s) ∈ R := by rw [← hfr]; exact Set.mem_range_self _
                have he : (s, (f (b s)).2) = f (b s) := Prod.ext hs'.symm rfl
                rw [he]
                exact hh
            have hproj : ∀ (R : Set (S × Z)), MeasurableSet R →
                ∀ (μ : Measure S), IsFiniteMeasure μ → NullMeasurableSet (Prod.fst '' R) μ := by
              intro R hR μ hμ
              obtain ⟨g, hgm, hg⟩ := hsel R hR μ hμ
              apply (measurableSet_toMeasurable μ (Prod.fst '' R)).nullMeasurableSet.congr
              filter_upwards [hg] with s hs
              apply propext
              constructor
              · intro hmem
                exact ⟨(s, g s), hs hmem, rfl⟩
              · intro hh
                exact subset_toMeasurable μ (Prod.fst '' R) hh
            have hvalue : ∀ (F : Set (S × Z)) (V : Z → ℝ) (v : S → ℝ),
                MeasurableSet F → Measurable V →
                (∀ s c, c < v s ↔ ∃ z, (s, z) ∈ F ∧ c < V z) →
                ∀ (μ : Measure S), IsFiniteMeasure μ → AEMeasurable v μ ∧
                  ∀ ε : ℝ, 0 < ε → ∃ g : S → Z, Measurable g ∧
                    ∀ᵐ s ∂μ, (s, g s) ∈ F ∧ v s - ε < V (g s) := by
              intro F V v hF hV hv μ hμ
              have hvm : AEMeasurable v μ := by
                apply NullMeasurable.aemeasurable
                change @Measurable (NullMeasurableSpace S μ) ℝ _ _ v
                apply measurable_of_Ioi
                intro c
                let R : Set (S × Z) := F ∩ {p | c < V p.2}
                have hR : MeasurableSet R := hF.inter (measurableSet_lt measurable_const (hV.comp measurable_snd))
                have he : v ⁻¹' Set.Ioi c = Prod.fst '' R := by
                  ext s
                  change c < v s ↔ ∃ p, p ∈ R ∧ p.1 = s
                  constructor
                  · intro h
                    obtain ⟨z, hz, hc⟩ := (hv s c).mp h
                    exact ⟨(s, z), ⟨hz, hc⟩, rfl⟩
                  · rintro ⟨⟨s', z⟩, ⟨hz, hc⟩, he⟩
                    change s' = s at he
                    subst s'
                    exact (hv s c).mpr ⟨z, hz, hc⟩
                change NullMeasurableSet (v ⁻¹' Set.Ioi c) μ
                rw [he]
                exact hproj R hR μ hμ
              refine ⟨hvm, ?_⟩
              intro ε hε
              let u := hvm.mk v
              let R : Set (S × Z) := F ∩ {p | u p.1 - ε < V p.2}
              have hR : MeasurableSet R := hF.inter
                (measurableSet_lt (((hvm.measurable_mk).comp measurable_fst).sub_const ε)
                  (hV.comp measurable_snd))
              have hmem : ∀ᵐ s ∂μ, s ∈ Prod.fst '' R := by
                filter_upwards [hvm.ae_eq_mk] with s hs
                obtain ⟨z, hz, hzc⟩ := (hv s (v s - ε)).mp (sub_lt_self _ hε)
                refine ⟨(s, z), ⟨hz, ?_⟩, rfl⟩
                change u s - ε < V z
                dsimp only [u]
                rw [← hs]
                exact hzc
              obtain ⟨g, hgm, hg⟩ := hsel R hR μ hμ
              refine ⟨g, hgm, ?_⟩
              filter_upwards [hg, hmem, hvm.ae_eq_mk] with s hs hmem hsEq
              have hh := hs (subset_toMeasurable μ _ hmem)
              refine ⟨hh.1, ?_⟩
              have hh2 : u s - ε < V (g s) := hh.2
              rw [hsEq]
              exact hh2
            have heq : ∀ (X B : Type _) [MeasurableSpace X] [MeasurableSpace B]
                [MeasurableSpace.CountablyGenerated X]
                (f g : B → Measure X), Measurable f → Measurable g →
                (∀ b, IsProbabilityMeasure (f b)) → (∀ b, IsProbabilityMeasure (g b)) →
                MeasurableSet {b | f b = g b} := by
              intro X B mX mB hX f g hf hg hfp hgp
              let C := generateSetAlgebra (MeasurableSpace.countableGeneratingSet X)
              have hCc : C.Countable := countable_generateSetAlgebra
                MeasurableSpace.countable_countableGeneratingSet
              letI : Countable C := hCc.to_subtype
              have hCg : mX = MeasurableSpace.generateFrom C := by
                dsimp only [C]
                rw [generateFrom_generateSetAlgebra_eq,
                  MeasurableSpace.generateFrom_countableGeneratingSet]
              have hCm : ∀ s : C, MeasurableSet (s : Set X) := by
                intro s
                rw [hCg]
                exact MeasurableSpace.measurableSet_generateFrom s.property
              have hCp : IsPiSystem C := fun s hs t ht _ => isSetAlgebra_generateSetAlgebra.inter_mem hs ht
              have hiff : ∀ b, f b = g b ↔ ∀ s : C, f b s = g b s := by
                intro b
                constructor
                · intro h s; rw [h]
                · intro h
                  letI : IsProbabilityMeasure (f b) := hfp b
                  letI : IsProbabilityMeasure (g b) := hgp b
                  exact MeasureTheory.ext_of_generate_finite C hCg hCp
                    (fun s hs => h ⟨s, hs⟩) (by simp)
              have hm : MeasurableSet {b | ∀ s : C, f b s = g b s} := by
                simp only [Set.ofPred_forall]
                exact MeasurableSet.iInter fun s => measurableSet_eq_fun
                  ((Measure.measurable_coe (hCm s)).comp hf) ((Measure.measurable_coe (hCm s)).comp hg)
              convert hm using 1
              ext b
              exact hiff b
            have hprobH : ∀ (P : Problem S A) (π : Plan (S := S) (A := A)) (s : S) (n : ℕ),
                IsProbabilityMeasure (DiscountedDP.Stationary.historyLaw P π s n) := by
              intro P π s n
              letI : IsMarkovKernel P.q := P.q_markov
              letI (n : ℕ) : IsMarkovKernel (π.κ n) := π.κ_markov n
              have hn : ∀ n, IsMarkovKernel (DiscountedDP.Stationary.nextKernel P n) := by
                intro n
                unfold DiscountedDP.Stationary.nextKernel
                infer_instance
              letI (n : ℕ) : IsMarkovKernel (DiscountedDP.Stationary.nextKernel P n) := hn n
              induction n with
              | zero =>
                change IsProbabilityMeasure (Measure.dirac (((fun i : Fin 0 => Fin.elim0 i), s) : Hist S A 0))
                exact Measure.dirac.isProbabilityMeasure
              | succ n ih =>
                letI := ih
                rw [DiscountedDP.Stationary.historyLaw]
                apply Measure.isProbabilityMeasure_map
                exact (by fun_prop : Measurable _).aemeasurable
            have hprobJ : ∀ (P : Problem S A) (π : Plan (S := S) (A := A)) (s : S) (n : ℕ),
                IsProbabilityMeasure (DiscountedDP.Stationary.stageLaw P π s n) := by
              intro P π s n
              letI : IsMarkovKernel P.q := P.q_markov
              letI : IsMarkovKernel (π.κ n) := π.κ_markov n
              letI := hprobH P π s n
              have hn : IsMarkovKernel (DiscountedDP.Stationary.nextKernel P n) := by
                unfold DiscountedDP.Stationary.nextKernel
                infer_instance
              letI := hn
              unfold DiscountedDP.Stationary.stageLaw
              infer_instance
            have hrbound : ∀ (P : Problem S A) (C : ℝ), (∀ x, |P.r x| ≤ C) →
                ∀ (π : Plan (S := S) (A := A)) (s : S) (n : ℕ),
                  |DiscountedDP.Stationary.stageReward P π s n| ≤ C := by
              intro P C hC π s n
              letI := hprobJ P π s n
              have hm : Measurable (fun x : (Hist S A n × A) × S => P.r (x.1.1.2, x.1.2, x.2)) :=
                P.r_measurable.comp (by fun_prop)
              have hi : Integrable (fun x : (Hist S A n × A) × S => P.r (x.1.1.2, x.1.2, x.2))
                  (DiscountedDP.Stationary.stageLaw P π s n) :=
                Integrable.of_bound hm.aestronglyMeasurable C (ae_of_all _ fun x => by
                  simpa only [Real.norm_eq_abs] using hC _)
              change |∫ x, P.r (x.1.1.2, x.1.2, x.2) ∂DiscountedDP.Stationary.stageLaw P π s n| ≤ C
              simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using
                (norm_integral_le_of_norm_le_const
                  (μ := DiscountedDP.Stationary.stageLaw P π s n)
                  (f := fun x : (Hist S A n × A) × S => P.r (x.1.1.2, x.1.2, x.2))
                  (ae_of_all _ fun x => by simpa only [Real.norm_eq_abs] using hC _))
            let app (n : ℕ) (x : (Hist S A n × A) × S) : Hist S A (n + 1) :=
              (Fin.snoc x.1.1.1 (x.1.1.2, x.1.2), x.2)
            have happ : ∀ n, app n = fun x : (Hist S A n × A) × S =>
                ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => S × A)
                  (Fin.last n)).symm ((x.1.1.2, x.1.2), x.1.1.1), x.2) := by
              intro n
              funext x
              apply Prod.ext
              · change Fin.snoc x.1.1.1 (x.1.1.2, x.1.2) =
                  @Fin.insertNth n (fun _ : Fin (n + 1) => S × A) (Fin.last n) (x.1.1.2, x.1.2) x.1.1.1
                exact (Fin.insertNth_last' _ _).symm
              · rfl
            have happm : ∀ n, Measurable (app n) := by
              intro n
              rw [happ]
              fun_prop
            have hhistRec : ∀ (P : Problem S A) (π : Plan (S := S) (A := A)) s n,
                DiscountedDP.Stationary.historyLaw P π s (n + 1) =
                  (DiscountedDP.Stationary.stageLaw P π s n).map (app n) := by
              intro P π s n
              rw [happ]
              rfl
            let start : (n : ℕ) → Hist S A n → S
              | 0 => fun h => h.2
              | n + 1 => fun h => (h.1 0).1
            have hstartm : ∀ n, Measurable (start n) := by
              intro n
              cases n with
              | zero => exact measurable_snd
              | succ n => exact ((measurable_pi_apply 0).comp measurable_fst).fst
            have hstartApp : ∀ n (x : (Hist S A n × A) × S), start (n + 1) (app n x) = start n x.1.1 := by
              intro n x
              cases n with
              | zero => simp [start, app, Fin.snoc_zero]
              | succ n =>
                change ((Fin.snoc x.1.1.1 (x.1.1.2, x.1.2) : Fin (n + 2) → S × A) (0 : Fin (n + 1)).castSucc).1 = _
                rw [Fin.snoc_castSucc]
            have hinit : ∀ (P : Problem S A) (π : Plan (S := S) (A := A)) s n,
                ∀ᵐ h ∂DiscountedDP.Stationary.historyLaw P π s n, start n h = s := by
              intro P π s n
              induction n with
              | zero =>
                change ∀ᵐ h ∂Measure.dirac (((fun i : Fin 0 => Fin.elim0 i), s) : Hist S A 0), start 0 h = s
                filter_upwards [ae_eq_dirac (fun h : Hist S A 0 => h.2)] with h hh
                exact hh
              | succ n ih =>
                rw [hhistRec]
                apply (ae_map_iff (happm n).aemeasurable
                  (measurableSet_eq_fun (hstartm (n + 1)) measurable_const)).mpr
                have h1 := Measure.ae_compProd_of_ae_fst (π.κ n)
                  (measurableSet_eq_fun (hstartm n) measurable_const) ih
                have h2 := Measure.ae_compProd_of_ae_fst (DiscountedDP.Stationary.nextKernel P n)
                  (measurableSet_eq_fun ((hstartm n).comp measurable_fst) measurable_const) h1
                filter_upwards [h2] with x hx
                simpa only [hstartApp, Function.comp_apply] using hx
            have hcode : ∀ P : Problem S A, ∃ (F : Set (S × Z)) (V : Z → ℝ),
                MeasurableSet F ∧ Measurable V ∧
                (∀ (π : Plan (S := S) (A := A)) s, ∃ z, (s, z) ∈ F ∧ V z = I P π s) ∧
                (∀ g : S → Z, Measurable g → ∃ π : Plan (S := S) (A := A),
                  ∀ s, (s, g s) ∈ F → I P π s = V (g s)) := by
              intro P
              letI : IsMarkovKernel P.q := P.q_markov
              choose Q hQ hQo using fun n : ℕ => huni ((Hist S A n × A) × S)
              letI (n : ℕ) : IsMarkovKernel (Q n) := hQ n
              let M (n : ℕ) : Kernel Z ((Hist S A n × A) × S) :=
                (Q n).comap (fun z => z n) (measurable_pi_apply n)
              letI (n : ℕ) : IsMarkovKernel (M n) := by dsimp [M]; infer_instance
              let B (n : ℕ) := Kernel.fst (M n)
              let H (n : ℕ) := Kernel.fst (B n)
              letI (n : ℕ) : IsMarkovKernel (B n) := by dsimp [B]; infer_instance
              letI (n : ℕ) : IsMarkovKernel (H n) := by dsimp [H]; infer_instance
              let N (n : ℕ) := DiscountedDP.Stationary.nextKernel P n
              letI (n : ℕ) : IsMarkovKernel (N n) := by
                dsimp [N, DiscountedDP.Stationary.nextKernel]
                infer_instance
              let C (n : ℕ) : Kernel Z ((Hist S A n × A) × S) :=
                B n ⊗ₖ (N n).comap Prod.snd measurable_snd
              letI (n : ℕ) : IsMarkovKernel (C n) := by dsimp [C]; infer_instance
              have hCa : ∀ n z, C n z = (B n z) ⊗ₘ N n := by
                intro n z
                ext E hE
                rw [Kernel.compProd_apply hE, Measure.compProd_apply hE]
                rfl
              let F : Set (S × Z) := {p |
                H 0 p.2 = Measure.dirac (((fun i : Fin 0 => Fin.elim0 i), p.1) : Hist S A 0) ∧
                (∀ n, C n p.2 = M n p.2) ∧
                ∀ n, (M n p.2).map (app n) = H (n + 1) p.2}
              have hFm : MeasurableSet F := by
                have h0 := heq (Hist S A 0) (S × Z)
                  (fun p => H 0 p.2)
                  (fun p => Measure.dirac (((fun i : Fin 0 => Fin.elim0 i), p.1) : Hist S A 0))
                  ((H 0).measurable.comp measurable_snd)
                  (Measure.measurable_dirac.comp (by fun_prop))
                  (fun _ => inferInstance) (fun _ => Measure.dirac.isProbabilityMeasure)
                have h1 : ∀ n, MeasurableSet {p : S × Z | C n p.2 = M n p.2} := by
                  intro n
                  exact heq _ _ _ _ ((C n).measurable.comp measurable_snd)
                    ((M n).measurable.comp measurable_snd) (fun _ => inferInstance) (fun _ => inferInstance)
                have h2 : ∀ n, MeasurableSet {p : S × Z | (M n p.2).map (app n) = H (n + 1) p.2} := by
                  intro n
                  exact heq _ _ _ _
                    ((Measure.measurable_map (app n) (happm n)).comp ((M n).measurable.comp measurable_snd))
                    ((H (n + 1)).measurable.comp measurable_snd)
                    (fun _ => Measure.isProbabilityMeasure_map (happm n).aemeasurable)
                    (fun _ => inferInstance)
                convert h0.inter ((MeasurableSet.iInter h1).inter (MeasurableSet.iInter h2)) using 1
                ext p
                simp only [F, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter]
                tauto
              let V : Z → ℝ := fun z => ∑' n : ℕ, P.β ^ n *
                ∫ x, P.r (x.1.1.2, x.1.2, x.2) ∂M n z
              have hVm : Measurable V := by
                apply Measurable.tsum
                intro n
                apply Measurable.const_mul
                exact ((P.r_measurable.comp (by fun_prop)).stronglyMeasurable.integral_kernel
                  (κ := M n)).measurable
              let K (n : ℕ) : Kernel (Z × Hist S A n) A := (B n).condKernel
              letI (n : ℕ) : IsMarkovKernel (K n) := by dsimp [K]; infer_instance
              have hd : ∀ n z, B n z = (H n z) ⊗ₘ (K n).comap (fun h => (z, h)) measurable_prodMk_left := by
                intro n z
                ext E hE
                conv_lhs => rw [← Kernel.disintegrate (B n) (K n)]
                rw [Kernel.compProd_apply hE, Measure.compProd_apply hE]
                rfl
              refine ⟨F, V, hFm, hVm, ?_, ?_⟩
              · intro π s
                letI (n : ℕ) : IsMarkovKernel (π.κ n) := π.κ_markov n
                letI (n : ℕ) := hprobH P π s n
                choose z hz using fun n : ℕ => hQo n (DiscountedDP.Stationary.stageLaw P π s n) (hprobJ P π s n)
                have hm : ∀ n, M n z = DiscountedDP.Stationary.stageLaw P π s n := by
                  intro n
                  exact hz n
                have hb : ∀ n, B n z = (DiscountedDP.Stationary.historyLaw P π s n) ⊗ₘ π.κ n := by
                  intro n
                  dsimp only [B]
                  rw [Kernel.fst_apply, hm]
                  change (DiscountedDP.Stationary.stageLaw P π s n).fst = _
                  exact Measure.fst_compProd _ _
                have hh : ∀ n, H n z = DiscountedDP.Stationary.historyLaw P π s n := by
                  intro n
                  dsimp only [H]
                  rw [Kernel.fst_apply, hb]
                  exact Measure.fst_compProd _ _
                refine ⟨z, ⟨?_, ?_, ?_⟩, ?_⟩
                · rw [hh]
                  rfl
                · intro n
                  rw [hCa, hb]
                  exact (hm n).symm
                · intro n
                  rw [hm, ← hhistRec, hh]
                · change (∑' n : ℕ, P.β ^ n * ∫ x, P.r (x.1.1.2, x.1.2, x.2) ∂M n z) = I P π s
                  unfold I
                  apply tsum_congr
                  intro n
                  rw [hm]
                  rfl
              · intro g hgm
                let π : Plan (S := S) (A := A) := {
                  κ := fun n => (K n).comap (fun h => (g (start n h), h))
                    ((hgm.comp (hstartm n)).prodMk measurable_id)
                  κ_markov := fun n => by infer_instance }
                refine ⟨π, ?_⟩
                intro s hs
                have hh : ∀ n, DiscountedDP.Stationary.historyLaw P π s n = H n (g s) := by
                  intro n
                  induction n with
                  | zero => exact hs.1.symm
                  | succ n ih =>
                    have hker : π.κ n =ᵐ[DiscountedDP.Stationary.historyLaw P π s n]
                        (K n).comap (fun h => (g s, h)) measurable_prodMk_left := by
                      filter_upwards [hinit P π s n] with h hh
                      dsimp only [π, Kernel.comap_apply]
                      rw [hh]
                    have hj : DiscountedDP.Stationary.stageLaw P π s n = M n (g s) := by
                      change ((DiscountedDP.Stationary.historyLaw P π s n) ⊗ₘ π.κ n) ⊗ₘ N n = M n (g s)
                      rw [Measure.compProd_congr hker, ih, ← hd, ← hCa]
                      exact hs.2.1 n
                    rw [hhistRec, hj]
                    exact hs.2.2 n
                have hj : ∀ n, DiscountedDP.Stationary.stageLaw P π s n = M n (g s) := by
                  intro n
                  have hker : π.κ n =ᵐ[DiscountedDP.Stationary.historyLaw P π s n]
                      (K n).comap (fun h => (g s, h)) measurable_prodMk_left := by
                    filter_upwards [hinit P π s n] with h hh
                    dsimp only [π, Kernel.comap_apply]
                    rw [hh]
                  change ((DiscountedDP.Stationary.historyLaw P π s n) ⊗ₘ π.κ n) ⊗ₘ N n = M n (g s)
                  rw [Measure.compProd_congr hker, hh, ← hd, ← hCa]
                  exact hs.2.1 n
                unfold I
                apply tsum_congr
                intro n
                dsimp only [DiscountedDP.Stationary.stageReward]
                rw [hj]
            let π0 : Plan (S := S) (A := A) := {
              κ := fun _ => Kernel.deterministic (fun _ => Classical.choice (inferInstance : Nonempty A)) measurable_const
              κ_markov := fun _ => by infer_instance }
            letI : Nonempty (Plan (S := S) (A := A)) := ⟨π0⟩
            have hreturn : ∀ P : Problem S A, ∃ D : ℝ, 0 ≤ D ∧
                (∀ (π : Plan (S := S) (A := A)) s, |I P π s| ≤ D) ∧
                ∀ s, |optReturn P s| ≤ D := by
              intro P
              obtain ⟨C, hC⟩ := P.r_bounded
              have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC
                (Classical.choice (inferInstance : Nonempty S),
                  Classical.choice (inferInstance : Nonempty A), Classical.choice (inferInstance : Nonempty S)))
              have hg : Summable (fun n : ℕ => P.β ^ n * C) :=
                (summable_geometric_of_abs_lt_one (by rw [abs_of_nonneg P.β_nonneg]; exact P.β_lt_one)).mul_right C
              have hn : ∀ (π : Plan (S := S) (A := A)) s n,
                  |P.β ^ n * DiscountedDP.Stationary.stageReward P π s n| ≤ P.β ^ n * C := by
                intro π s n
                rw [abs_mul, abs_of_nonneg (pow_nonneg P.β_nonneg n)]
                exact mul_le_mul_of_nonneg_left (hrbound P C hC π s n) (pow_nonneg P.β_nonneg n)
              have hsum : ∀ (π : Plan (S := S) (A := A)) s,
                  Summable (fun n : ℕ => P.β ^ n * DiscountedDP.Stationary.stageReward P π s n) := by
                intro π s
                exact hg.of_norm_bounded (fun n => by simpa only [Real.norm_eq_abs] using hn π s n)
              let D := ∑' n : ℕ, P.β ^ n * C
              have hD0 : 0 ≤ D := tsum_nonneg (fun n => mul_nonneg (pow_nonneg P.β_nonneg n) hC0)
              have hret : ∀ (π : Plan (S := S) (A := A)) s, |I P π s| ≤ D := by
                intro π s
                apply abs_le.mpr
                constructor
                · change -D ≤ ∑' n : ℕ, P.β ^ n * DiscountedDP.Stationary.stageReward P π s n
                  calc
                    -D = ∑' n : ℕ, -(P.β ^ n * C) := tsum_neg.symm
                    _ ≤ _ := Summable.tsum_le_tsum (fun n => (abs_le.mp (hn π s n)).1) hg.neg (hsum π s)
                · exact Summable.tsum_le_tsum (fun n => (abs_le.mp (hn π s n)).2) (hsum π s) hg
              have hb : ∀ s, BddAbove (Set.range (fun π : Plan (S := S) (A := A) => I P π s)) := by
                intro s
                refine ⟨D, ?_⟩
                rintro _ ⟨π, rfl⟩
                exact (abs_le.mp (hret π s)).2
              refine ⟨D, hD0, hret, ?_⟩
              intro s
              apply abs_le.mpr
              constructor
              · exact (abs_le.mp (hret π0 s)).1.trans (le_ciSup (hb s) π0)
              · exact ciSup_le (fun π => (abs_le.mp (hret π s)).2)
            have hregular : ∀ (P : Problem S A) (μ : Measure S), IsFiniteMeasure μ →
                AEMeasurable (optReturn P) μ ∧
                ∀ ε : ℝ, 0 < ε → ∃ π : Plan (S := S) (A := A),
                  ∀ᵐ s ∂μ, optReturn P s - ε < I P π s := by
              intro P μ hμ
              obtain ⟨D, hD0, hret, hopt⟩ := hreturn P
              obtain ⟨F, V, hF, hV, hforward, hback⟩ := hcode P
              have hb : ∀ s, BddAbove (Set.range (fun π : Plan (S := S) (A := A) => I P π s)) := by
                intro s
                refine ⟨D, ?_⟩
                rintro _ ⟨π, rfl⟩
                exact (abs_le.mp (hret π s)).2
              have hv : ∀ s c, c < optReturn P s ↔ ∃ z, (s, z) ∈ F ∧ c < V z := by
                intro s c
                constructor
                · intro hc
                  obtain ⟨π, hπ⟩ := (lt_ciSup_iff (hb s)).mp hc
                  obtain ⟨z, hz, hzv⟩ := hforward π s
                  exact ⟨z, hz, by rwa [hzv]⟩
                · rintro ⟨z, hz, hzc⟩
                  obtain ⟨π, hπ⟩ := hback (fun _ => z) measurable_const
                  rw [← hπ s hz] at hzc
                  exact hzc.trans_le (le_ciSup (hb s) π)
              obtain ⟨hvm, hchoose⟩ := hvalue F V (optReturn P) hF hV hv μ hμ
              refine ⟨hvm, ?_⟩
              intro ε hε
              obtain ⟨g, hgm, hg⟩ := hchoose ε hε
              obtain ⟨π, hπ⟩ := hback g hgm
              refine ⟨π, ?_⟩
              filter_upwards [hg] with s hs
              rw [hπ s hs.1]
              exact hs.2
            have hnext : ∀ (P : Problem S A) n (h : Hist S A n) a,
                DiscountedDP.Stationary.nextKernel P n (h, a) = P.q (h.2, a) := by
              intro P n h a
              simp only [DiscountedDP.Stationary.nextKernel, Kernel.comp_deterministic_eq_comap,
                Kernel.comap_apply]
            let back (P : Problem S A) (π : Plan (S := S) (A := A)) (n : ℕ)
                (f : Hist S A (n + 1) → ℝ) (h : Hist S A n) : ℝ :=
              ∫ a, ∫ t, f (app n ((h, a), t)) ∂P.q (h.2, a) ∂π.κ n h
            have hbackBM : ∀ (P : Problem S A) (π : Plan (S := S) (A := A)) n
                (f : Hist S A (n + 1) → ℝ) C, Measurable f → (∀ h, |f h| ≤ C) →
                Measurable (back P π n f) ∧ ∀ h, |back P π n f h| ≤ C := by
              intro P π n f C hf hC
              letI : IsMarkovKernel P.q := P.q_markov
              letI : IsMarkovKernel (π.κ n) := π.κ_markov n
              have hn : IsMarkovKernel (DiscountedDP.Stationary.nextKernel P n) := by
                unfold DiscountedDP.Stationary.nextKernel
                infer_instance
              letI := hn
              have hm : Measurable (fun x : (Hist S A n × A) × S => f (app n x)) := hf.comp (happm n)
              have hm1 : Measurable (fun ha : Hist S A n × A =>
                  ∫ t, f (app n (ha, t)) ∂P.q (ha.1.2, ha.2)) := by
                simpa only [hnext] using (hm.stronglyMeasurable.integral_kernel_prod_right'
                  (κ := DiscountedDP.Stationary.nextKernel P n)).measurable
              have hb1 : ∀ ha : Hist S A n × A,
                  |∫ t, f (app n (ha, t)) ∂P.q (ha.1.2, ha.2)| ≤ C := by
                intro ha
                simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using
                  (norm_integral_le_of_norm_le_const (μ := P.q (ha.1.2, ha.2))
                    (f := fun t => f (app n (ha, t)))
                    (ae_of_all _ fun t => by simpa only [Real.norm_eq_abs] using hC _))
              refine ⟨hm1.stronglyMeasurable.integral_kernel_prod_right'.measurable, ?_⟩
              intro h
              simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using
                (norm_integral_le_of_norm_le_const (μ := π.κ n h)
                  (f := fun a => ∫ t, f (app n ((h, a), t)) ∂P.q (h.2, a))
                  (ae_of_all _ fun a => by simpa only [Real.norm_eq_abs] using hb1 (h, a)))
            have hstep : ∀ (P : Problem S A) (π : Plan (S := S) (A := A)) s n
                (f : Hist S A (n + 1) → ℝ) C, Measurable f → (∀ h, |f h| ≤ C) →
                (∫ h, f h ∂DiscountedDP.Stationary.historyLaw P π s (n + 1)) =
                  ∫ h, back P π n f h ∂DiscountedDP.Stationary.historyLaw P π s n := by
              intro P π s n f C hf hC
              letI : IsMarkovKernel P.q := P.q_markov
              letI : IsMarkovKernel (π.κ n) := π.κ_markov n
              letI := hprobH P π s n
              have hn : IsMarkovKernel (DiscountedDP.Stationary.nextKernel P n) := by
                unfold DiscountedDP.Stationary.nextKernel
                infer_instance
              letI := hn
              rw [hhistRec, integral_map (happm n).aemeasurable hf.aestronglyMeasurable]
              have hi : Integrable (fun x : (Hist S A n × A) × S => f (app n x))
                  (DiscountedDP.Stationary.stageLaw P π s n) :=
                Integrable.of_bound (hf.comp (happm n)).aestronglyMeasurable C
                  (ae_of_all _ fun x => by simpa only [Real.norm_eq_abs] using hC _)
              change (∫ x, f (app n x) ∂((DiscountedDP.Stationary.historyLaw P π s n) ⊗ₘ π.κ n) ⊗ₘ
                DiscountedDP.Stationary.nextKernel P n) = _
              rw [Measure.integral_compProd hi]
              have hbm := hbackBM P π n f C hf hC
              have hm1 : Measurable (fun ha : Hist S A n × A =>
                  ∫ t, f (app n (ha, t)) ∂DiscountedDP.Stationary.nextKernel P n ha) :=
                ((hf.comp (happm n)).stronglyMeasurable.integral_kernel_prod_right').measurable
              have hb1 : ∀ ha : Hist S A n × A,
                  |∫ t, f (app n (ha, t)) ∂DiscountedDP.Stationary.nextKernel P n ha| ≤ C := by
                intro ha
                simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using
                  (norm_integral_le_of_norm_le_const
                    (μ := DiscountedDP.Stationary.nextKernel P n ha)
                    (f := fun t => f (app n (ha, t)))
                    (ae_of_all _ fun t => by simpa only [Real.norm_eq_abs] using hC _))
              rw [Measure.integral_compProd (Integrable.of_bound hm1.aestronglyMeasurable C
                (ae_of_all _ fun ha => by simpa only [Real.norm_eq_abs] using hb1 ha))]
              simp only [back, hnext]
            have hevalm : ∀ (P : Problem S A) (π : Plan (S := S) (A := A)) n
                (f : Hist S A n → ℝ) C, Measurable f → (∀ h, |f h| ≤ C) →
                Measurable (fun s => ∫ h, f h ∂DiscountedDP.Stationary.historyLaw P π s n) := by
              intro P π n
              induction n with
              | zero =>
                intro f C hf hC
                have he : (fun s => ∫ h, f h ∂DiscountedDP.Stationary.historyLaw P π s 0) =
                    (fun s => f (((fun i : Fin 0 => Fin.elim0 i), s) : Hist S A 0)) := by
                  funext s
                  exact integral_dirac' _ _ hf.stronglyMeasurable
                rw [he]
                exact hf.comp (by fun_prop)
              | succ n ih =>
                intro f C hf hC
                have hm := hbackBM P π n f C hf hC
                have hh := ih (back P π n f) C hm.1 hm.2
                have he : (fun s => ∫ h, f h ∂DiscountedDP.Stationary.historyLaw P π s (n + 1)) =
                    (fun s => ∫ h, back P π n f h ∂DiscountedDP.Stationary.historyLaw P π s n) :=
                  funext fun s => hstep P π s n f C hf hC
                rw [he]
                exact hh
            let pref (a : A) (π : Plan (S := S) (A := A)) :=
              NegativeDP.Switching.prefixPlan ⟨fun _ : S => a, measurable_const⟩ π
            have hpref0 : ∀ a π (h : Hist S A 0), (pref a π).κ 0 h = Measure.dirac a := by
              intro a π h
              rfl
            have hprefSucc : ∀ a π n (h : Hist S A (n + 1)),
                (pref a π).κ (n + 1) h = π.κ n (NegativeDP.Switching.Hist.tail h) := by
              intro a π n h
              rfl
            have htailApp : ∀ n (x : (Hist S A (n + 1) × A) × S),
                NegativeDP.Switching.Hist.tail (app (n + 1) x) =
                  app n ((NegativeDP.Switching.Hist.tail x.1.1, x.1.2), x.2) := by
              intro n x
              apply Prod.ext
              · funext i
                refine Fin.lastCases ?_ (fun j => ?_) i
                · simp only [NegativeDP.Switching.Hist.tail, app, Fin.succ_last, Fin.snoc_last]
                · change (Fin.snoc x.1.1.1 (x.1.1.2, x.1.2) : Fin (n + 2) → S × A) j.castSucc.succ =
                    (Fin.snoc (fun k : Fin n => x.1.1.1 k.succ) (x.1.1.2, x.1.2) : Fin (n + 1) → S × A) j.castSucc
                  rw [← Fin.castSucc_succ, Fin.snoc_castSucc, Fin.snoc_castSucc]
              · rfl
            have hprefHist : ∀ (P : Problem S A) (π : Plan (S := S) (A := A)) a n
                (f : Hist S A n → ℝ) C, Measurable f → (∀ h, |f h| ≤ C) → ∀ s,
                (∫ h, f (NegativeDP.Switching.Hist.tail h)
                  ∂DiscountedDP.Stationary.historyLaw P (pref a π) s (n + 1)) =
                ∫ t, (∫ h, f h ∂DiscountedDP.Stationary.historyLaw P π t n) ∂P.q (s, a) := by
              intro P π a n
              induction n with
              | zero =>
                intro f C hf hC s
                have hm : Measurable (fun h : Hist S A 1 => f (NegativeDP.Switching.Hist.tail h)) :=
                  hf.comp (NegativeDP.Switching.Hist.measurable_tail 0)
                rw [hstep P (pref a π) s 0 _ C hm (fun h => hC _)]
                have hb := hbackBM P (pref a π) 0 _ C hm (fun h => hC _)
                change (∫ h, back P (pref a π) 0 (fun h => f (NegativeDP.Switching.Hist.tail h)) h
                  ∂Measure.dirac (((fun i : Fin 0 => Fin.elim0 i), s) : Hist S A 0)) = _
                refine (integral_dirac' _ _ hb.1.stronglyMeasurable).trans ?_
                dsimp only [back]
                set_option backward.isDefEq.respectTransparency.types false in
                rw [hpref0, integral_dirac]
                congr 1
                funext t
                calc
                  f (NegativeDP.Switching.Hist.tail (app 0 (((((fun i : Fin 0 => Fin.elim0 i), s), a)), t))) =
                    f (((fun i : Fin 0 => Fin.elim0 i), t) : Hist S A 0) := by
                      apply congrArg f
                      exact Prod.ext (Subsingleton.elim _ _) rfl
                  _ = ∫ h, f h ∂DiscountedDP.Stationary.historyLaw P π t 0 :=
                    (integral_dirac' _ _ hf.stronglyMeasurable).symm
              | succ n ih =>
                intro f C hf hC s
                have hm : Measurable (fun h : Hist S A (n + 2) => f (NegativeDP.Switching.Hist.tail h)) :=
                  hf.comp (NegativeDP.Switching.Hist.measurable_tail (n + 1))
                rw [hstep P (pref a π) s (n + 1) _ C hm (fun h => hC _)]
                have he : back P (pref a π) (n + 1) (fun h => f (NegativeDP.Switching.Hist.tail h)) =
                    fun h => back P π n f (NegativeDP.Switching.Hist.tail h) := by
                  funext h
                  simp only [back, hprefSucc, htailApp]
                  rfl
                rw [he]
                have hb := hbackBM P π n f C hf hC
                rw [ih _ C hb.1 hb.2 s]
                congr 1
                funext t
                exact (hstep P π t n f C hf hC).symm
            let rewardHist (P : Problem S A) (n : ℕ) (h : Hist S A (n + 1)) :=
              P.r ((h.1 (Fin.last n)).1, (h.1 (Fin.last n)).2, h.2)
            have hrhm : ∀ (P : Problem S A) n, Measurable (rewardHist P n) := by
              intro P n
              exact P.r_measurable.comp (by fun_prop)
            have hrewardHist : ∀ (P : Problem S A) (π : Plan (S := S) (A := A)) s n,
                DiscountedDP.Stationary.stageReward P π s n =
                  ∫ h, rewardHist P n h ∂DiscountedDP.Stationary.historyLaw P π s (n + 1) := by
              intro P π s n
              rw [hhistRec, integral_map (happm n).aemeasurable (hrhm P n).aestronglyMeasurable]
              simp only [rewardHist, app, Fin.snoc_last, DiscountedDP.Stationary.stageReward]
            have hstageMeas : ∀ (P : Problem S A) (π : Plan (S := S) (A := A)) n,
                Measurable (fun s => DiscountedDP.Stationary.stageReward P π s n) := by
              intro P π n
              obtain ⟨C, hC⟩ := P.r_bounded
              have hm := hevalm P π (n + 1) (rewardHist P n) C (hrhm P n) (fun h => hC _)
              simpa only [← hrewardHist] using hm
            have hIMeas : ∀ (P : Problem S A) (π : Plan (S := S) (A := A)), Measurable (I P π) := by
              intro P π
              exact Measurable.tsum fun n => (hstageMeas P π n).const_mul (P.β ^ n)
            have hprefStage : ∀ (P : Problem S A) (π : Plan (S := S) (A := A)) a s n,
                DiscountedDP.Stationary.stageReward P (pref a π) s (n + 1) =
                  ∫ t, DiscountedDP.Stationary.stageReward P π t n ∂P.q (s, a) := by
              intro P π a s n
              obtain ⟨C, hC⟩ := P.r_bounded
              rw [hrewardHist]
              have he : rewardHist P (n + 1) = fun h => rewardHist P n (NegativeDP.Switching.Hist.tail h) := by
                funext h
                simp only [rewardHist, NegativeDP.Switching.Hist.tail, Fin.succ_last]
              rw [he, hprefHist P π a (n + 1) (rewardHist P n) C (hrhm P n) (fun h => hC _)]
              simp only [← hrewardHist]
            have hprefStage0 : ∀ (P : Problem S A) (π : Plan (S := S) (A := A)) a s,
                DiscountedDP.Stationary.stageReward P (pref a π) s 0 =
                  ∫ t, P.r (s, a, t) ∂P.q (s, a) := by
              intro P π a s
              obtain ⟨C, hC⟩ := P.r_bounded
              rw [hrewardHist, hstep P (pref a π) s 0 _ C (hrhm P 0) (fun h => hC _)]
              simp only [DiscountedDP.Stationary.historyLaw, integral_dirac, back, hpref0,
                rewardHist, app, Fin.snoc_last]
              exact integral_dirac _ _
            have hrewardInt : ∀ (P : Problem S A) s a,
                Integrable (fun t => P.r (s, a, t)) (P.q (s, a)) := by
              intro P s a
              letI : IsMarkovKernel P.q := P.q_markov
              obtain ⟨C, hC⟩ := P.r_bounded
              exact Integrable.of_bound (P.r_measurable.comp (by fun_prop)).aestronglyMeasurable C
                (ae_of_all _ fun t => by simpa only [Real.norm_eq_abs] using hC (s, a, t))
            have hoptInt : ∀ (P : Problem S A) s a,
                Integrable (optReturn P) (P.q (s, a)) := by
              intro P s a
              letI : IsMarkovKernel P.q := P.q_markov
              obtain ⟨D, hD0, hret, hopt⟩ := hreturn P
              exact Integrable.of_bound (hregular P (P.q (s, a)) inferInstance).1.aestronglyMeasurable D
                (ae_of_all _ fun t => by simpa only [Real.norm_eq_abs] using hopt t)
            have hIInt : ∀ (P : Problem S A) (π : Plan (S := S) (A := A)) s a,
                Integrable (I P π) (P.q (s, a)) := by
              intro P π s a
              letI : IsMarkovKernel P.q := P.q_markov
              obtain ⟨D, hD0, hret, hopt⟩ := hreturn P
              exact Integrable.of_bound (hIMeas P π).aestronglyMeasurable D
                (ae_of_all _ fun t => by simpa only [Real.norm_eq_abs] using hret π t)
            have hprefI : ∀ (P : Problem S A) (π : Plan (S := S) (A := A)) a s,
                I P (pref a π) s = Ta P a (I P π) s := by
              intro P π a s
              letI : IsMarkovKernel P.q := P.q_markov
              obtain ⟨C, hC⟩ := P.r_bounded
              have hg : Summable (fun n : ℕ => P.β ^ n * C) :=
                (summable_geometric_of_abs_lt_one (by rw [abs_of_nonneg P.β_nonneg]; exact P.β_lt_one)).mul_right C
              have hn : ∀ (σ : Plan (S := S) (A := A)) t n,
                  ‖P.β ^ n * DiscountedDP.Stationary.stageReward P σ t n‖ ≤ P.β ^ n * C := by
                intro σ t n
                rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg P.β_nonneg n)]
                exact mul_le_mul_of_nonneg_left (hrbound P C hC σ t n) (pow_nonneg P.β_nonneg n)
              have hsum : ∀ (σ : Plan (S := S) (A := A)) t,
                  Summable (fun n : ℕ => P.β ^ n * DiscountedDP.Stationary.stageReward P σ t n) :=
                fun σ t => hg.of_norm_bounded (hn σ t)
              let φ (n : ℕ) (t : S) := P.β ^ n * DiscountedDP.Stationary.stageReward P π t n
              have hφm : ∀ n, Measurable (φ n) := fun n => (hstageMeas P π n).const_mul _
              have hφi : ∀ n, Integrable (φ n) (P.q (s, a)) := fun n =>
                Integrable.of_bound (hφm n).aestronglyMeasurable (P.β ^ n * C)
                  (ae_of_all _ fun t => hn π t n)
              have hφsum : Summable (fun n => ∫ t, ‖φ n t‖ ∂P.q (s, a)) := by
                apply hg.of_norm_bounded
                intro n
                simpa only [probReal_univ, mul_one] using
                  (norm_integral_le_of_norm_le_const (μ := P.q (s, a)) (f := fun t => ‖φ n t‖)
                    (ae_of_all _ fun t => by simpa only [norm_norm] using hn π t n))
              have ht : (∑' n : ℕ, ∫ t, φ n t ∂P.q (s, a)) = ∫ t, I P π t ∂P.q (s, a) :=
                integral_tsum_of_summable_integral_norm hφi hφsum
              calc
                I P (pref a π) s = (∫ t, P.r (s, a, t) ∂P.q (s, a)) +
                    ∑' n : ℕ, P.β ^ (n + 1) * ∫ t, DiscountedDP.Stationary.stageReward P π t n ∂P.q (s, a) := by
                  rw [I, (hsum (pref a π) s).tsum_eq_zero_add]
                  simp only [pow_zero, one_mul, hprefStage0, hprefStage]
                _ = (∫ t, P.r (s, a, t) ∂P.q (s, a)) +
                    P.β * (∑' n : ℕ, ∫ t, φ n t ∂P.q (s, a)) := by
                  congr 1
                  rw [← tsum_mul_left]
                  apply tsum_congr
                  intro n
                  rw [show (∫ t, φ n t ∂P.q (s, a)) =
                    P.β ^ n * ∫ t, DiscountedDP.Stationary.stageReward P π t n ∂P.q (s, a) from integral_const_mul _ _]
                  rw [pow_succ]
                  ring
                _ = (∫ t, P.r (s, a, t) ∂P.q (s, a)) + P.β * ∫ t, I P π t ∂P.q (s, a) := by rw [ht]
                _ = Ta P a (I P π) s := by
                  dsimp only [Ta]
                  rw [integral_add (hrewardInt P s a) ((hIInt P π s a).const_mul P.β), integral_const_mul]
            have hsuper : ∀ (P : Problem S A) s a, Ta P a (optReturn P) s ≤ optReturn P s := by
              intro P s a
              letI : IsMarkovKernel P.q := P.q_markov
              obtain ⟨D, hD0, hret, hopt⟩ := hreturn P
              have hb : BddAbove (Set.range (fun π : Plan (S := S) (A := A) => I P π s)) := by
                refine ⟨D, ?_⟩
                rintro _ ⟨π, rfl⟩
                exact (abs_le.mp (hret π s)).2
              apply le_of_forall_pos_le_add
              intro ε hε
              obtain ⟨π, hπ⟩ := (hregular P (P.q (s, a)) inferInstance).2 ε hε
              have hi := (hrewardInt P s a).add ((hIInt P π s a).const_mul P.β)
              have hio := (hrewardInt P s a).add ((hoptInt P s a).const_mul P.β)
              have hle : Ta P a (optReturn P) s ≤ Ta P a (I P π) s + P.β * ε := by
                calc
                  Ta P a (optReturn P) s ≤ ∫ t, (P.r (s, a, t) + P.β * I P π t) + P.β * ε ∂P.q (s, a) := by
                    apply integral_mono_ae hio (hi.add (integrable_const _))
                    filter_upwards [hπ] with t ht
                    have : optReturn P t ≤ I P π t + ε := by linarith
                    change P.r (s, a, t) + P.β * optReturn P t ≤
                      (P.r (s, a, t) + P.β * I P π t) + P.β * ε
                    nlinarith [P.β_nonneg]
                  _ = Ta P a (I P π) s + P.β * ε := by
                    change _ = (∫ t, P.r (s, a, t) + P.β * I P π t ∂P.q (s, a)) + P.β * ε
                    simpa only [Pi.add_apply, integral_const, probReal_univ, one_smul] using
                      integral_add hi (integrable_const (P.β * ε))
              rw [← hprefI] at hle
              have hbest : I P (pref a π) s ≤ optReturn P s := le_ciSup hb _
              have hβε : P.β * ε ≤ ε := by nlinarith [P.β_lt_one]
              linarith
            have hoptCompInt : ∀ (P : Problem S A) (X : Type _) [MeasurableSpace X]
                (μ : Measure X), IsProbabilityMeasure μ → ∀ f : X → S, Measurable f →
                Integrable (fun x => optReturn P (f x)) μ := by
              intro P X mX μ hμ f hf
              letI := hμ
              have hmap : IsProbabilityMeasure (μ.map f) := Measure.isProbabilityMeasure_map hf.aemeasurable
              letI := hmap
              obtain ⟨D, hD0, hret, hopt⟩ := hreturn P
              have hm := (hregular P (μ.map f) inferInstance).1.comp_measurable hf
              exact Integrable.of_bound hm.aestronglyMeasurable D
                (ae_of_all _ fun x => by simpa only [Real.norm_eq_abs] using hopt (f x))
            have hstageEval : ∀ (P : Problem S A) (π : Plan (S := S) (A := A)) s n,
                Integrable (fun ha : Hist S A n × A => Ta P ha.2 (optReturn P) ha.1.2)
                  ((DiscountedDP.Stationary.historyLaw P π s n) ⊗ₘ π.κ n) ∧
                DiscountedDP.Stationary.stageReward P π s n + P.β *
                  (∫ h : Hist S A (n + 1), optReturn P h.2 ∂DiscountedDP.Stationary.historyLaw P π s (n + 1)) =
                ∫ ha : Hist S A n × A, Ta P ha.2 (optReturn P) ha.1.2
                  ∂((DiscountedDP.Stationary.historyLaw P π s n) ⊗ₘ π.κ n) := by
              intro P π s n
              letI : IsMarkovKernel P.q := P.q_markov
              letI : IsMarkovKernel (π.κ n) := π.κ_markov n
              letI := hprobH P π s n
              letI := hprobH P π s (n + 1)
              letI := hprobJ P π s n
              have hn : IsMarkovKernel (DiscountedDP.Stationary.nextKernel P n) := by
                unfold DiscountedDP.Stationary.nextKernel
                infer_instance
              letI := hn
              obtain ⟨C, hC⟩ := P.r_bounded
              let G : (Hist S A n × A) × S → ℝ := fun x =>
                P.r (x.1.1.2, x.1.2, x.2) + P.β * optReturn P x.2
              have hir : Integrable (fun x : (Hist S A n × A) × S => P.r (x.1.1.2, x.1.2, x.2))
                  (DiscountedDP.Stationary.stageLaw P π s n) :=
                Integrable.of_bound (P.r_measurable.comp (by fun_prop)).aestronglyMeasurable C
                  (ae_of_all _ fun x => by simpa only [Real.norm_eq_abs] using hC _)
              have hiu := hoptCompInt P ((Hist S A n × A) × S)
                (DiscountedDP.Stationary.stageLaw P π s n) inferInstance Prod.snd measurable_snd
              have hiG : Integrable G (DiscountedDP.Stationary.stageLaw P π s n) := hir.add (hiu.const_mul P.β)
              change Integrable G (((DiscountedDP.Stationary.historyLaw P π s n) ⊗ₘ π.κ n) ⊗ₘ
                DiscountedDP.Stationary.nextKernel P n) at hiG
              have hiInner : Integrable (fun ha : Hist S A n × A =>
                  ∫ t, G (ha, t) ∂DiscountedDP.Stationary.nextKernel P n ha)
                  ((DiscountedDP.Stationary.historyLaw P π s n) ⊗ₘ π.κ n) := by
                exact hiG.integral_compProd
              have hiT : Integrable (fun ha : Hist S A n × A => Ta P ha.2 (optReturn P) ha.1.2)
                  ((DiscountedDP.Stationary.historyLaw P π s n) ⊗ₘ π.κ n) := by
                simpa only [G, Ta, hnext] using hiInner
              have hiun := hoptCompInt P (Hist S A (n + 1))
                (DiscountedDP.Stationary.historyLaw P π s (n + 1)) inferInstance Prod.snd measurable_snd
              have hexp : (∫ h : Hist S A (n + 1), optReturn P h.2
                  ∂DiscountedDP.Stationary.historyLaw P π s (n + 1)) =
                  ∫ x : (Hist S A n × A) × S, optReturn P x.2 ∂DiscountedDP.Stationary.stageLaw P π s n := by
                have hm : Integrable (fun h : Hist S A (n + 1) => optReturn P h.2)
                    ((DiscountedDP.Stationary.stageLaw P π s n).map (app n)) := by
                  rw [← hhistRec]
                  exact hiun
                rw [hhistRec]
                exact integral_map (happm n).aemeasurable hm.aestronglyMeasurable
              refine ⟨hiT, ?_⟩
              calc
                _ = ∫ x, G x ∂DiscountedDP.Stationary.stageLaw P π s n := by
                  dsimp only [G]
                  rw [integral_add hir (hiu.const_mul P.β), integral_const_mul, hexp]
                  rfl
                _ = ∫ ha : Hist S A n × A, Ta P ha.2 (optReturn P) ha.1.2
                    ∂((DiscountedDP.Stationary.historyLaw P π s n) ⊗ₘ π.κ n) := by
                  change (∫ x, G x ∂((DiscountedDP.Stationary.historyLaw P π s n) ⊗ₘ π.κ n) ⊗ₘ
                    DiscountedDP.Stationary.nextKernel P n) = _
                  rw [Measure.integral_compProd hiG]
                  simp only [G, Ta, hnext]
            have htelStep : ∀ (P : Problem S A) (π : Plan (S := S) (A := A)) s n,
                DiscountedDP.Stationary.stageReward P π s n + P.β *
                  (∫ h : Hist S A (n + 1), optReturn P h.2 ∂DiscountedDP.Stationary.historyLaw P π s (n + 1)) ≤
                ∫ h : Hist S A n, optReturn P h.2 ∂DiscountedDP.Stationary.historyLaw P π s n := by
              intro P π s n
              letI : IsMarkovKernel (π.κ n) := π.κ_markov n
              letI := hprobH P π s n
              obtain ⟨hiT, he⟩ := hstageEval P π s n
              have hiu := hoptCompInt P (Hist S A n × A)
                ((DiscountedDP.Stationary.historyLaw P π s n) ⊗ₘ π.κ n) inferInstance
                (fun ha => ha.1.2) (by fun_prop)
              rw [he]
              calc
                _ ≤ ∫ ha : Hist S A n × A, optReturn P ha.1.2
                    ∂((DiscountedDP.Stationary.historyLaw P π s n) ⊗ₘ π.κ n) :=
                  integral_mono_ae hiT hiu (ae_of_all _ fun ha => hsuper P _ _)
                _ = _ := by
                  rw [Measure.integral_compProd hiu]
                  simp only [integral_const, probReal_univ, one_smul]
            have hfirst : ∀ (P : Problem S A) (π : Plan (S := S) (A := A)) s,
                DiscountedDP.Stationary.stageReward P π s 0 + P.β *
                  (∫ h : Hist S A 1, optReturn P h.2 ∂DiscountedDP.Stationary.historyLaw P π s 1) ≤
                ⨆ a : A, Ta P a (optReturn P) s := by
              intro P π s
              letI : IsMarkovKernel (π.κ 0) := π.κ_markov 0
              letI := hprobH P π s 0
              obtain ⟨hiT, he⟩ := hstageEval P π s 0
              have hb : BddAbove (Set.range (fun a : A => Ta P a (optReturn P) s)) :=
                ⟨optReturn P s, by rintro _ ⟨a, rfl⟩; exact hsuper P s a⟩
              have hh : ∀ᵐ h ∂DiscountedDP.Stationary.historyLaw P π s 0, h.2 = s := hinit P π s 0
              have hha := Measure.ae_compProd_of_ae_fst (π.κ 0)
                (measurableSet_eq_fun measurable_snd measurable_const) hh
              rw [he]
              calc
                _ ≤ ∫ _ha : Hist S A 0 × A, (⨆ a : A, Ta P a (optReturn P) s)
                    ∂((DiscountedDP.Stationary.historyLaw P π s 0) ⊗ₘ π.κ 0) := by
                  apply integral_mono_ae hiT (integrable_const _)
                  filter_upwards [hha] with ha hh
                  rw [hh]
                  exact le_ciSup hb ha.2
                _ = _ := by rw [integral_const]; simp only [probReal_univ, one_smul]
            have hbellman : ∀ (P : Problem S A) s, optReturn P s = ⨆ a : A, Ta P a (optReturn P) s := by
              intro P s
              apply le_antisymm
              · apply ciSup_le
                intro π
                obtain ⟨D, hD0, hret, hopt⟩ := hreturn P
                obtain ⟨C, hC⟩ := P.r_bounded
                let E (n : ℕ) := ∫ h : Hist S A n, optReturn P h.2 ∂DiscountedDP.Stationary.historyLaw P π s n
                have hE : ∀ n, |E n| ≤ D := by
                  intro n
                  letI := hprobH P π s n
                  simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using
                    (norm_integral_le_of_norm_le_const
                      (μ := DiscountedDP.Stationary.historyLaw P π s n)
                      (f := fun h : Hist S A n => optReturn P h.2)
                      (ae_of_all _ fun h => by simpa only [Real.norm_eq_abs] using hopt h.2))
                have hg : Summable (fun n : ℕ => P.β ^ n * C) :=
                  (summable_geometric_of_abs_lt_one (by rw [abs_of_nonneg P.β_nonneg]; exact P.β_lt_one)).mul_right C
                have hs : Summable (fun n : ℕ => P.β ^ n * DiscountedDP.Stationary.stageReward P π s n) := by
                  apply hg.of_norm_bounded
                  intro n
                  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg P.β_nonneg n)]
                  exact mul_le_mul_of_nonneg_left (hrbound P C hC π s n) (pow_nonneg P.β_nonneg n)
                have hpartial : ∀ n : ℕ,
                    (∑ j ∈ Finset.range (n + 1), P.β ^ j * DiscountedDP.Stationary.stageReward P π s j) +
                      P.β ^ (n + 1) * E (n + 1) ≤ ⨆ a : A, Ta P a (optReturn P) s := by
                  intro n
                  induction n with
                  | zero =>
                    simpa only [Nat.zero_add, Finset.sum_range_one, pow_zero, one_mul, pow_one, E] using hfirst P π s
                  | succ n ih =>
                    have ht : DiscountedDP.Stationary.stageReward P π s (n + 1) + P.β * E (n + 1 + 1) ≤ E (n + 1) :=
                      htelStep P π s (n + 1)
                    rw [Finset.sum_range_succ]
                    have ht' := mul_le_mul_of_nonneg_left ht (pow_nonneg P.β_nonneg (n + 1))
                    rw [pow_succ P.β (n + 1)]
                    nlinarith
                have hp : Tendsto (fun n : ℕ => P.β ^ (n + 1)) atTop (𝓝 0) :=
                  (tendsto_pow_atTop_nhds_zero_of_lt_one P.β_nonneg P.β_lt_one).comp (tendsto_add_atTop_nat 1)
                have ht : Tendsto (fun n : ℕ => P.β ^ (n + 1) * E (n + 1)) atTop (𝓝 0) := by
                  apply squeeze_zero_norm (a := fun n => P.β ^ (n + 1) * D)
                  · intro n
                    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg P.β_nonneg (n + 1))]
                    exact mul_le_mul_of_nonneg_left (hE (n + 1)) (pow_nonneg P.β_nonneg (n + 1))
                  · simpa only [zero_mul] using hp.mul_const D
                have hsl : Tendsto (fun n : ℕ => ∑ j ∈ Finset.range (n + 1),
                    P.β ^ j * DiscountedDP.Stationary.stageReward P π s j) atTop (𝓝 (I P π s)) :=
                  hs.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
                have hlim := hsl.add ht
                have hle := le_of_tendsto hlim (Eventually.of_forall hpartial)
                simpa only [add_zero] using hle
              · exact ciSup_le (fun a => hsuper P s a)
            have hcompare : ∀ (P : Problem S A) (u v : S → ℝ),
                (∃ C : ℝ, ∀ s, u s - v s ≤ C) →
                (∀ s a, Integrable (fun t => P.r (s, a, t) + P.β * u t) (P.q (s, a))) →
                (∀ s a, Integrable (fun t => P.r (s, a, t) + P.β * v t) (P.q (s, a))) →
                (∀ s, u s = ⨆ a : A, Ta P a u s) →
                (∀ s a, Ta P a v s ≤ v s) → ∀ s, u s ≤ v s := by
              intro P u v hbound hiu hiv huf hv
              letI : IsMarkovKernel P.q := P.q_markov
              obtain ⟨C, hC⟩ := hbound
              let m := ⨆ s : S, u s - v s
              have hb : BddAbove (Set.range (fun s => u s - v s)) := ⟨C, by rintro _ ⟨s, rfl⟩; exact hC s⟩
              have hm : ∀ s, u s - v s ≤ m := fun s => le_ciSup hb s
              have hTa : ∀ s a, Ta P a u s ≤ Ta P a v s + P.β * m := by
                intro s a
                calc
                  Ta P a u s ≤ ∫ t, (P.r (s, a, t) + P.β * v t) + P.β * m ∂P.q (s, a) := by
                    apply integral_mono_ae (hiu s a) ((hiv s a).add (integrable_const _))
                    apply ae_of_all
                    intro t
                    change P.r (s, a, t) + P.β * u t ≤ P.r (s, a, t) + P.β * v t + P.β * m
                    nlinarith [hm t, P.β_nonneg]
                  _ = Ta P a v s + P.β * m := by
                    simpa only [Ta, Pi.add_apply, integral_const, probReal_univ, one_smul] using
                      integral_add (hiv s a) (integrable_const (P.β * m))
              have hp : ∀ s, u s - v s ≤ P.β * m := by
                intro s
                have hh : (⨆ a : A, Ta P a u s) ≤ v s + P.β * m :=
                  ciSup_le (fun a => (hTa s a).trans (by linarith [hv s a]))
                rw [← huf] at hh
                linarith
              have hmm : m ≤ P.β * m := ciSup_le hp
              have hm0 : m ≤ 0 := by nlinarith [P.β_lt_one]
              intro s
              have := (hm s).trans hm0
              linarith
            have hunique : ∀ (P : Problem S A) (w : S → ℝ),
                (∃ C : ℝ, ∀ s, |w s| ≤ C) →
                (∀ s a, AEStronglyMeasurable (fun t => P.r (s, a, t) + P.β * w t) (P.q (s, a))) →
                (∀ s, w s = ⨆ a : A, Ta P a w s) → w = optReturn P := by
              intro P w hwb hwm hw
              letI : IsMarkovKernel P.q := P.q_markov
              obtain ⟨C, hC⟩ := P.r_bounded
              obtain ⟨D, hD⟩ := hwb
              obtain ⟨B, hB0, hret, hopt⟩ := hreturn P
              have hbnd : ∀ s a t, ‖P.r (s, a, t) + P.β * w t‖ ≤ C + P.β * D := by
                intro s a t
                calc
                  _ ≤ |P.r (s, a, t)| + |P.β * w t| := by simpa only [Real.norm_eq_abs] using abs_add_le (P.r (s, a, t)) (P.β * w t)
                  _ ≤ C + P.β * D := by
                    rw [abs_mul, abs_of_nonneg P.β_nonneg]
                    exact add_le_add (hC _) (mul_le_mul_of_nonneg_left (hD t) P.β_nonneg)
              have hiw : ∀ s a, Integrable (fun t => P.r (s, a, t) + P.β * w t) (P.q (s, a)) :=
                fun s a => Integrable.of_bound (hwm s a) (C + P.β * D) (ae_of_all _ (hbnd s a))
              have hio : ∀ s a, Integrable (fun t => P.r (s, a, t) + P.β * optReturn P t) (P.q (s, a)) :=
                fun s a => (hrewardInt P s a).add ((hoptInt P s a).const_mul P.β)
              have hex : ∀ s a, Ta P a w s ≤ w s := by
                intro s a
                have hb : BddAbove (Set.range (fun a : A => Ta P a w s)) := by
                  refine ⟨C + P.β * D, ?_⟩
                  rintro _ ⟨a, rfl⟩
                  have hh := norm_integral_le_of_norm_le_const (μ := P.q (s, a)) (ae_of_all _ (hbnd s a))
                  have hh' : |Ta P a w s| ≤ C + P.β * D := by
                    simpa only [Real.norm_eq_abs, probReal_univ, mul_one, Ta] using hh
                  exact (le_abs_self _).trans hh'
                rw [hw]
                exact le_ciSup hb a
              have hwo : ∀ s, w s ≤ optReturn P s := hcompare P w (optReturn P)
                ⟨D + B, fun s => by have h1 := abs_le.mp (hD s); have h2 := abs_le.mp (hopt s); linarith⟩
                hiw hio hw (hsuper P)
              have how : ∀ s, optReturn P s ≤ w s := hcompare P (optReturn P) w
                ⟨B + D, fun s => by have h1 := abs_le.mp (hD s); have h2 := abs_le.mp (hopt s); linarith⟩
                hio hiw (hbellman P) hex
              exact funext fun s => le_antisymm (hwo s) (how s)
            have hsameStage : ∀ (P Q : Problem S A), P.q = Q.q → P.r = Q.r →
                ∀ (π : Plan (S := S) (A := A)) s n,
                  DiscountedDP.Stationary.stageReward P π s n = DiscountedDP.Stationary.stageReward Q π s n := by
              intro P Q hq hr π s n
              have hH : ∀ n, DiscountedDP.Stationary.historyLaw P π s n = DiscountedDP.Stationary.historyLaw Q π s n := by
                intro n
                induction n with
                | zero => rfl
                | succ n ih =>
                  rw [hhistRec, hhistRec]
                  congr 1
                  dsimp only [DiscountedDP.Stationary.stageLaw, DiscountedDP.Stationary.nextKernel]
                  rw [ih, hq]
              dsimp only [DiscountedDP.Stationary.stageReward, DiscountedDP.Stationary.stageLaw,
                DiscountedDP.Stationary.nextKernel]
              rw [hH, hq, hr]
            constructor
            · intro P
              exact ⟨hbellman P, hunique P⟩
            · intro P
              letI : IsMarkovKernel P.q := P.q_markov
              obtain ⟨R, hR, hretBound⟩ := P.return_bounded
              let L (π : Plan (S := S) (A := A)) (s : S) (n : ℕ) :=
                DiscountedDP.Stationary.stageReward P.toDisc π s n
              have hL0 : ∀ π s n, 0 ≤ L π s n := by
                intro π s n
                exact integral_nonneg (fun x => P.r_nonneg _)
              have hgain : ∀ π s n, P.stageGain π s n = ENNReal.ofReal (L π s n) := by
                intro π s n
                letI := hprobJ P.toDisc π s n
                obtain ⟨C, hC⟩ := P.r_bounded
                have hi : Integrable (fun x : (Hist S A n × A) × S => P.r (x.1.1.2, x.1.2, x.2))
                    (DiscountedDP.Stationary.stageLaw P.toDisc π s n) :=
                  Integrable.of_bound (P.r_measurable.comp (by fun_prop)).aestronglyMeasurable C
                    (ae_of_all _ fun x => by
                      rw [Real.norm_eq_abs, abs_of_nonneg (P.r_nonneg _)]
                      exact hC _)
                exact (ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun x => P.r_nonneg _)).symm
              have hfinite : ∀ π s, P.IE π s ≠ ⊤ := fun π s =>
                ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hretBound π s)
              have hLsum : ∀ π s, Summable (L π s) := by
                intro π s
                have hh : (∑' n : ℕ, ENNReal.ofReal (L π s n)) ≠ ⊤ := by
                  simpa only [Pos.Data.IE, hgain] using hfinite π s
                have hs := ENNReal.summable_toReal hh
                simpa only [ENNReal.toReal_ofReal (hL0 π s _)] using hs
              have hPI : ∀ π s, Pos.I P π s = ∑' n : ℕ, L π s n := by
                intro π s
                change (∑' n : ℕ, P.stageGain π s n).toReal = _
                simp_rw [hgain]
                rw [ENNReal.tsum_toReal_eq (fun _ => ENNReal.ofReal_ne_top)]
                simp only [ENNReal.toReal_ofReal (hL0 π s _)]
              have hPI0 : ∀ π s, 0 ≤ Pos.I P π s := fun _ _ => ENNReal.toReal_nonneg
              have hPIR : ∀ π s, Pos.I P π s ≤ R := by
                intro π s
                have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hretBound π s)
                change (P.IE π s).toReal ≤ R
                simpa only [ENNReal.toReal_ofReal hR.le] using hh
              have hbPos : ∀ s, BddAbove (Set.range (fun π : Plan (S := S) (A := A) => Pos.I P π s)) := by
                intro s
                exact ⟨R, by rintro _ ⟨π, rfl⟩; exact hPIR π s⟩
              have hv0 : ∀ s, 0 ≤ Pos.optReturn P s := fun s => (hPI0 π0 s).trans (le_ciSup (hbPos s) π0)
              have hvR : ∀ s, Pos.optReturn P s ≤ R := fun s => ciSup_le (fun π => hPIR π s)
              let d (n : ℕ) : ℝ := (n : ℝ) / ((n : ℝ) + 1)
              have hd0 : ∀ n, 0 ≤ d n := fun n => div_nonneg (Nat.cast_nonneg n) (by positivity)
              have hd1 : ∀ n, d n < 1 := by
                intro n
                exact (div_lt_one (by positivity : (0 : ℝ) < (n : ℝ) + 1)).mpr (by linarith)
              have hdt : Tendsto d atTop (𝓝 1) := by
                have he : d = fun n : ℕ => 1 - 1 / ((n : ℝ) + 1) := by
                  funext n
                  dsimp only [d]
                  field_simp
                  <;> ring
                rw [he]
                simpa only [sub_zero] using
                  (tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
              let PD (n : ℕ) : Problem S A := { P.toDisc with
                β := d n
                β_nonneg := hd0 n
                β_lt_one := hd1 n }
              have hID : ∀ n π s, I (PD n) π s = ∑' k : ℕ, d n ^ k * L π s k := by
                intro n π s
                apply tsum_congr
                intro k
                rw [hsameStage (PD n) P.toDisc rfl rfl]
              have hID0 : ∀ n π s, 0 ≤ I (PD n) π s := by
                intro n π s
                rw [hID]
                exact tsum_nonneg (fun k => mul_nonneg (pow_nonneg (hd0 n) k) (hL0 π s k))
              have hIDle : ∀ n π s, I (PD n) π s ≤ Pos.I P π s := by
                intro n π s
                rw [hID, hPI]
                have hb : ∀ k, ‖d n ^ k * L π s k‖ ≤ L π s k := by
                  intro k
                  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg (hd0 n) k) (hL0 π s k))]
                  exact (mul_le_mul_of_nonneg_right (pow_le_one₀ (hd0 n) (hd1 n).le) (hL0 π s k)).trans_eq (one_mul _)
                exact Summable.tsum_le_tsum (fun k => (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hb k))
                  ((hLsum π s).of_norm_bounded hb) (hLsum π s)
              have hbD : ∀ n s, BddAbove (Set.range (fun π : Plan (S := S) (A := A) => I (PD n) π s)) := by
                intro n s
                exact ⟨R, by rintro _ ⟨π, rfl⟩; exact (hIDle n π s).trans (hPIR π s)⟩
              have hVD0 : ∀ n s, 0 ≤ optReturn (PD n) s := fun n s =>
                (hID0 n π0 s).trans (le_ciSup (hbD n s) π0)
              have hVDle : ∀ n s, optReturn (PD n) s ≤ Pos.optReturn P s := by
                intro n s
                exact ciSup_le (fun π => (hIDle n π s).trans (le_ciSup (hbPos s) π))
              have hVDR : ∀ n s, optReturn (PD n) s ≤ R := fun n s => (hVDle n s).trans (hvR s)
              have hIlim : ∀ π s, Tendsto (fun n => I (PD n) π s) atTop (𝓝 (Pos.I P π s)) := by
                intro π s
                simp only [hID, hPI]
                apply tendsto_tsum_of_dominated_convergence (hLsum π s)
                · intro k
                  simpa only [one_pow, one_mul] using (hdt.pow k).mul_const (L π s k)
                · apply Eventually.of_forall
                  intro n k
                  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg (hd0 n) k) (hL0 π s k))]
                  exact (mul_le_mul_of_nonneg_right (pow_le_one₀ (hd0 n) (hd1 n).le) (hL0 π s k)).trans_eq (one_mul _)
              have hVlim : ∀ s, Tendsto (fun n => optReturn (PD n) s) atTop (𝓝 (Pos.optReturn P s)) := by
                intro s
                apply tendsto_order.mpr
                constructor
                · intro c hc
                  obtain ⟨π, hπ⟩ := (lt_ciSup_iff (hbPos s)).mp hc
                  filter_upwards [(tendsto_order.mp (hIlim π s)).1 c hπ] with n hn
                  exact hn.trans_le (le_ciSup (hbD n s) π)
                · intro c hc
                  exact Eventually.of_forall (fun n => (hVDle n s).trans_lt hc)
              have hvAE : ∀ (μ : Measure S), IsFiniteMeasure μ → AEMeasurable (Pos.optReturn P) μ := by
                intro μ hμ
                exact aemeasurable_of_tendsto_metrizable_ae atTop
                  (fun n => (hregular (PD n) μ hμ).1) (ae_of_all _ hVlim)
              have hvInt : ∀ s a, Integrable (Pos.optReturn P) (P.q (s, a)) := by
                intro s a
                exact Integrable.of_bound (hvAE (P.q (s, a)) inferInstance).aestronglyMeasurable R
                  (ae_of_all _ fun t => by
                    rw [Real.norm_eq_abs, abs_of_nonneg (hv0 t)]
                    exact hvR t)
              obtain ⟨C, hC⟩ := P.r_bounded
              have hTaLim : ∀ s a, Tendsto (fun n => Ta (PD n) a (optReturn (PD n)) s) atTop
                  (𝓝 (Pos.Ta P a (Pos.optReturn P) s)) := by
                intro s a
                change Tendsto (fun n => ∫ t, P.r (s, a, t) + d n * optReturn (PD n) t ∂P.q (s, a)) atTop
                  (𝓝 (∫ t, P.r (s, a, t) + Pos.optReturn P t ∂P.q (s, a)))
                apply tendsto_integral_of_dominated_convergence (fun _ => C + R)
                · intro n
                  exact ((hrewardInt (PD n) s a).add ((hoptInt (PD n) s a).const_mul (d n))).aestronglyMeasurable
                · exact integrable_const _
                · intro n
                  apply ae_of_all
                  intro t
                  rw [Real.norm_eq_abs, abs_of_nonneg
                    (add_nonneg (P.r_nonneg _) (mul_nonneg (hd0 n) (hVD0 n t)))]
                  have hmul : d n * optReturn (PD n) t ≤ optReturn (PD n) t := by
                    nlinarith [hd1 n, hVD0 n t]
                  linarith [hC (s, a, t), hVDR n t]
                · apply ae_of_all
                  intro t
                  simpa only [one_mul] using
                    (tendsto_const_nhds.add (hdt.mul (hVlim t)))
              have hPsuper : ∀ s a, Pos.Ta P a (Pos.optReturn P) s ≤ Pos.optReturn P s := by
                intro s a
                exact le_of_tendsto_of_tendsto (hTaLim s a) (hVlim s)
                  (Eventually.of_forall (fun n => hsuper (PD n) s a))
              have hTaMon : ∀ n s a, Ta (PD n) a (optReturn (PD n)) s ≤ Pos.Ta P a (Pos.optReturn P) s := by
                intro n s a
                apply integral_mono_ae
                  ((hrewardInt (PD n) s a).add ((hoptInt (PD n) s a).const_mul (d n)))
                  ((hrewardInt P.toDisc s a).add (hvInt s a))
                apply ae_of_all
                intro t
                change P.r (s, a, t) + d n * optReturn (PD n) t ≤ P.r (s, a, t) + Pos.optReturn P t
                have hm : d n * optReturn (PD n) t ≤ optReturn (PD n) t := by
                  nlinarith [hd1 n, hVD0 n t]
                linarith [hVDle n t]
              have hPbellman : ∀ s, Pos.optReturn P s = ⨆ a : A, Pos.Ta P a (Pos.optReturn P) s := by
                intro s
                apply le_antisymm
                · have hb : BddAbove (Set.range (fun a : A => Pos.Ta P a (Pos.optReturn P) s)) :=
                    ⟨Pos.optReturn P s, by rintro _ ⟨a, rfl⟩; exact hPsuper s a⟩
                  apply le_of_tendsto (hVlim s)
                  apply Eventually.of_forall
                  intro n
                  rw [hbellman]
                  exact ciSup_le (fun a => (hTaMon n s a).trans (le_ciSup hb a))
                · exact ciSup_le (fun a => hPsuper s a)
              refine ⟨hPbellman, ?_⟩
              intro w hw0 hwm hw
              have hE : ∀ s a, (∫⁻ t, ENNReal.ofReal (P.r (s, a, t) + w t) ∂P.q (s, a)) ≤ ENNReal.ofReal (w s) := by
                intro s a
                rw [hw]
                exact le_iSup (fun a : A => ∫⁻ t, ENNReal.ofReal (P.r (s, a, t) + w t) ∂P.q (s, a)) a
              have hiRW : ∀ s a, Integrable (fun t => P.r (s, a, t) + w t) (P.q (s, a)) := by
                intro s a
                have hm : AEMeasurable (fun t => P.r (s, a, t) + w t) (P.q (s, a)) :=
                  (P.r_measurable.comp (by fun_prop)).aemeasurable.add (hwm s a)
                refine ⟨hm.aestronglyMeasurable, ?_⟩
                apply (hasFiniteIntegral_iff_ofReal
                  (ae_of_all _ fun t => add_nonneg (P.r_nonneg _) (hw0 t))).mpr
                exact (hE s a).trans_lt ENNReal.ofReal_lt_top
              have hiW : ∀ s a, Integrable w (P.q (s, a)) := by
                intro s a
                have hh := (hiRW s a).sub (hrewardInt P.toDisc s a)
                change Integrable (fun t => (P.r (s, a, t) + w t) - P.r (s, a, t)) (P.q (s, a)) at hh
                simpa only [add_sub_cancel_left] using hh
              have hReal : ∀ s a, (∫ t, P.r (s, a, t) + w t ∂P.q (s, a)) ≤ w s := by
                intro s a
                apply (ENNReal.ofReal_le_ofReal_iff (hw0 s)).mp
                rw [ofReal_integral_eq_lintegral_ofReal (hiRW s a)
                  (ae_of_all _ fun t => add_nonneg (P.r_nonneg _) (hw0 t))]
                exact hE s a
              have hExc : ∀ n s a, Ta (PD n) a w s ≤ w s := by
                intro n s a
                calc
                  Ta (PD n) a w s ≤ ∫ t, P.r (s, a, t) + w t ∂P.q (s, a) := by
                    apply integral_mono_ae
                      ((hrewardInt P.toDisc s a).add ((hiW s a).const_mul (d n))) (hiRW s a)
                    apply ae_of_all
                    intro t
                    change P.r (s, a, t) + d n * w t ≤ P.r (s, a, t) + w t
                    nlinarith [hd1 n, hw0 t]
                  _ ≤ w s := hReal s a
              have hComp : ∀ n s, optReturn (PD n) s ≤ w s := by
                intro n
                apply hcompare (PD n) (optReturn (PD n)) w
                · refine ⟨R, ?_⟩
                  intro s
                  linarith [hVDR n s, hw0 s]
                · intro s a
                  exact (hrewardInt (PD n) s a).add ((hoptInt (PD n) s a).const_mul (d n))
                · intro s a
                  exact (hrewardInt P.toDisc s a).add ((hiW s a).const_mul (d n))
                · exact hbellman (PD n)
                · exact hExc n
              intro s
              exact le_of_tendsto (hVlim s) (Eventually.of_forall (fun n => hComp n s))
          )
