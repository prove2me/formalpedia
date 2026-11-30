-- Prove2me | solution 1 for SaddleSplit.Async.Supplement.lemma_A_5
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:16:50.508262+00:00
-- url     : https://prove2.me/submissions/2145cba5-def0-423e-bd7c-516b1a4ac5a5

import Mathlib
import Definitions.hex_b1.hex_a3.Def_SaddleSplit_Async_Supplement_Setting

open SaddleSplit
open SaddleSplit.Async
open SaddleSplit.Async.Supplement

open InnerProductSpace Filter Topology
open ThreeOpSplitting.Convergence

/-- Lemma A.5, p. 32: for a nonempty closed convex `Z` in a real Hilbert space `𝒦` and a run of
(A.4) started at `x₀ = x 0`: (i) `‖x_n − x₀‖ ⩽ ‖x_{n+1} − x₀‖ ⩽ ‖proj_Z x₀ − x₀‖` for every `n`;
(ii) `Σ‖x_{n+1} − x_n‖² < +∞` and `Σ‖proj_{H_n} x_n − x_n‖² < +∞`; (iii) if every weak sequential
cluster point of `(x_n)` lies in `Z`, then `x_n → proj_Z x₀`. -/
theorem solution {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (Z : Set E) (hZne : Z.Nonempty) (hZcl : IsClosed Z) (hZcv : Convex ℝ Z)
    (x t : ℕ → E) (η Δ κ lam : ℕ → ℝ) (hrun : IsHaugazeauRun Z x t η Δ κ lam) :
    (∀ n, ‖x n - x 0‖ ≤ ‖x (n + 1) - x 0‖ ∧ ‖x (n + 1) - x 0‖ ≤ ‖proj Z (x 0) - x 0‖) ∧
    (Summable (fun n => ‖x (n + 1) - x n‖ ^ 2) ∧
      Summable (fun n => ‖proj (halfSpace (t n) (η n)) (x n) - x n‖ ^ 2)) ∧
    ((∀ (y : E) (k : ℕ → ℕ), StrictMono k → WeakTendsto (x ∘ k) y → y ∈ Z) →
      Tendsto x atTop (𝓝 (proj Z (x 0)))) := by
        classical
        have hgeom : ∀ (a b v : E) (δ : ℝ), 0 < δ →
            (∃ z : E, ⟪z - b, a - b⟫_ℝ ≤ 0 ∧ ⟪z - b, v⟫_ℝ ≤ -δ) →
            let kl := Xi δ (‖v‖ ^ 2) (‖a - b‖ ^ 2) ⟪a - b, v⟫_ℝ
            let q := (1 - kl.1) • a + kl.1 • b - kl.2 • v
            ⟪q - b, a - b⟫_ℝ ≤ 0 ∧ ⟪q - b, v⟫_ℝ = -δ ∧
            (∀ z : E, ⟪z - b, a - b⟫_ℝ ≤ 0 → ⟪z - b, v⟫_ℝ ≤ -δ →
              ⟪a - q, z - q⟫_ℝ ≤ 0) := by
          intro a b v δ hδ ⟨z, hzd, hzv⟩
          let d := a - b
          let τ := ‖v‖ ^ 2
          let σ := ‖d‖ ^ 2
          let c := ⟪d, v⟫_ℝ
          let ρ := τ * σ - c ^ 2
          have hv : v ≠ 0 := by
            intro hv
            simp only [hv, inner_zero_right] at hzv
            linarith
          have hτ : 0 < τ := sq_pos_of_pos (norm_pos_iff.mpr hv)
          have hσ : 0 ≤ σ := sq_nonneg _
          have hρ : 0 ≤ ρ := by
            have hh := real_inner_mul_inner_self_le d v
            rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hh
            dsimp [ρ, τ, σ, c]
            nlinarith
          have hd : ⟪d, d⟫_ℝ = σ := real_inner_self_eq_norm_sq d
          have ht : ⟪v, v⟫_ℝ = τ := real_inner_self_eq_norm_sq v
          have htd : ⟪v, d⟫_ℝ = c := real_inner_comm _ _
          have hcert : ∀ (q : E) (A B : ℝ),
              0 ≤ A → 0 ≤ B → a - q = A • d + B • v →
              ⟪q - b, d⟫_ℝ ≤ 0 → ⟪q - b, v⟫_ℝ = -δ →
              A * ⟪q - b, d⟫_ℝ = 0 →
              ⟪q - b, d⟫_ℝ ≤ 0 ∧ ⟪q - b, v⟫_ℝ = -δ ∧
              (∀ w : E, ⟪w - b, d⟫_ℝ ≤ 0 → ⟪w - b, v⟫_ℝ ≤ -δ →
                ⟪a - q, w - q⟫_ℝ ≤ 0) := by
            intro q A B hA hB he hqd hqv hcomp
            refine ⟨hqd, hqv, ?_⟩
            intro w hwd hwv
            rw [he]
            have hew : w - q = (w - b) - (q - b) := by abel
            rw [hew]
            simp only [inner_add_left, real_inner_smul_left]
            rw [inner_sub_right d (w - b) (q - b), inner_sub_right v (w - b) (q - b), ← real_inner_comm d (w - b),
              ← real_inner_comm d (q - b), ← real_inner_comm v (w - b), ← real_inner_comm v (q - b)]
            nlinarith [mul_nonpos_of_nonneg_of_nonpos hA hwd,
              mul_nonpos_of_nonneg_of_nonpos hB (show ⟪w - b, v⟫_ℝ + δ ≤ 0 by linarith)]
          change ⟪((1 - (Xi δ τ σ c).1) • a + (Xi δ τ σ c).1 • b - (Xi δ τ σ c).2 • v) - b, d⟫_ℝ ≤ 0 ∧
            ⟪((1 - (Xi δ τ σ c).1) • a + (Xi δ τ σ c).1 • b - (Xi δ τ σ c).2 • v) - b, v⟫_ℝ = -δ ∧
            (∀ w : E, ⟪w - b, d⟫_ℝ ≤ 0 → ⟪w - b, v⟫_ℝ ≤ -δ →
              ⟪a - ((1 - (Xi δ τ σ c).1) • a + (Xi δ τ σ c).1 • b - (Xi δ τ σ c).2 • v),
                w - ((1 - (Xi δ τ σ c).1) • a + (Xi δ τ σ c).1 • b - (Xi δ τ σ c).2 • v)⟫_ℝ ≤ 0)
          by_cases hr : ρ = 0
          · have hrel : τ • d - c • v = 0 := by
              apply (inner_self_eq_zero (𝕜 := ℝ)).mp
              simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
                conj_trivial, hd, ht, htd]
              change τ * (τ * σ - c * c) - c * (τ * c - c * τ) = 0
              dsimp [ρ] at hr
              nlinarith
            have hrelw := congrArg (fun u : E => ⟪z - b, u⟫_ℝ) hrel
            simp only [inner_sub_right, inner_smul_right, inner_zero_right] at hrelw
            have hc : 0 ≤ c := by
              by_contra hn
              have hc : c < 0 := lt_of_not_ge hn
              have hh := mul_le_mul_of_nonpos_left hzv (le_of_lt hc)
              change ⟪z - b, d⟫_ℝ ≤ 0 at hzd
              nlinarith [mul_nonpos_of_nonneg_of_nonpos (le_of_lt hτ) hzd]
            have hrel2 : d = (c / τ) • v := by
              have hh : τ • d = c • v := sub_eq_zero.mp hrel
              calc d = τ⁻¹ • (τ • d) := by rw [smul_smul, inv_mul_cancel₀ (ne_of_gt hτ), one_smul]
                   _ = (c / τ) • v := by rw [hh, smul_smul]; congr 1; ring
            simp only [Xi, show τ * σ - c ^ 2 = 0 from hr, ↓reduceIte, Prod.fst, Prod.snd,
              sub_self, zero_smul, one_smul, zero_add]
            apply hcert (b - (δ / τ) • v) 0 ((c + δ) / τ)
            · exact le_rfl
            · exact div_nonneg (by linarith) (le_of_lt hτ)
            · rw [zero_smul, zero_add]
              have he : a - (b - (δ / τ) • v) = d + (δ / τ) • v := by dsimp [d]; abel
              rw [he, hrel2, ← add_smul]
              congr 1
              ring
            · simp only [sub_sub_cancel_left, inner_neg_left, inner_smul_left, conj_trivial, htd]
              exact neg_nonpos.mpr (mul_nonneg (div_nonneg (le_of_lt hδ) (le_of_lt hτ)) hc)
            · simp only [sub_sub_cancel_left, inner_neg_left, inner_smul_left, conj_trivial, ht]
              field_simp
            · simp
          · have hrpos : 0 < ρ := lt_of_le_of_ne hρ (Ne.symm hr)
            by_cases hcase : ρ ≤ c * δ
            · have hc : 0 < c := by nlinarith
              simp only [Xi, show τ * σ - c ^ 2 ≠ 0 from hr, ↓reduceIte,
                show τ * σ - c ^ 2 ≤ c * δ from hcase, Prod.fst, Prod.snd,
                sub_zero, one_smul, zero_smul, add_zero]
              apply hcert (a - ((δ + c) / τ) • v) 0 ((δ + c) / τ)
              · exact le_rfl
              · exact div_nonneg (by linarith) (le_of_lt hτ)
              · module
              · have he : a - ((δ + c) / τ) • v - b = d - ((δ + c) / τ) • v := by dsimp [d]; abel <;> rfl
                rw [he]
                simp only [inner_sub_left, inner_smul_left, conj_trivial, hd, htd]
                rw [div_mul_eq_mul_div]
                apply (sub_nonpos.mpr ((le_div_iff₀ hτ).mpr ?_))
                dsimp [ρ] at hcase
                nlinarith
              · have he : a - ((δ + c) / τ) • v - b = d - ((δ + c) / τ) • v := by dsimp [d]; abel <;> rfl
                rw [he]
                simp only [inner_sub_left, inner_smul_left, conj_trivial, ht]
                change c - (δ + c) / τ * τ = -δ
                field_simp
                <;> ring
              · simp
            · have hk : 0 ≤ 1 - c * δ / ρ := by
                have hh : c * δ / ρ < 1 := (div_lt_one hrpos).mpr (lt_of_not_ge hcase)
                linarith
              simp only [Xi, show τ * σ - c ^ 2 ≠ 0 from hr, ↓reduceIte,
                show ¬ τ * σ - c ^ 2 ≤ c * δ from hcase, Prod.fst, Prod.snd]
              let q := (1 - (1 - c * δ / ρ)) • a + (1 - c * δ / ρ) • b - (σ * δ / ρ) • v
              have he : q - b = (c * δ / ρ) • d - (σ * δ / ρ) • v := by dsimp [q, d]; module
              have hqd : ⟪q - b, d⟫_ℝ = 0 := by
                rw [he]
                simp only [inner_sub_left, inner_smul_left, conj_trivial, hd, htd]
                ring
              have hqv : ⟪q - b, v⟫_ℝ = -δ := by
                rw [he]
                simp only [inner_sub_left, inner_smul_left, conj_trivial, ht]
                change c * δ / ρ * c - σ * δ / ρ * τ = -δ
                field_simp [ne_of_gt hrpos]
                dsimp [ρ]
                <;> ring
              apply hcert q (1 - c * δ / ρ) (σ * δ / ρ) hk
                (div_nonneg (mul_nonneg hσ (le_of_lt hδ)) (le_of_lt hrpos))
              · dsimp [q, d]; module
              · exact le_of_eq hqd
              · exact hqv
              · rw [hqd, mul_zero]
        have hnearest : ∀ (C : Set E), C.Nonempty → IsClosed C → Convex ℝ C →
            ∀ a : E, IsNearest C a (proj C a) := by
          intro C hne hcl hcv a
          obtain ⟨p, hp, hmin⟩ := exists_norm_eq_iInf_of_complete_convex hne hcl.isComplete hcv a
          have hex : ∃ p, IsNearest C a p := by
            refine ⟨p, hp, ?_⟩
            intro q hq
            rw [hmin]
            exact ciInf_le (f := fun w : C => ‖a - w‖) ⟨0, by rintro _ ⟨w, rfl⟩; exact norm_nonneg _⟩ ⟨q, hq⟩
          simpa only [proj, dif_pos hex] using hex.choose_spec
        have hproj := hnearest Z hZne hZcl hZcv (x 0)
        letI : Nonempty Z := hZne.to_subtype
        have hprojvar : ∀ z ∈ Z, ⟪x 0 - proj Z (x 0), z - proj Z (x 0)⟫_ℝ ≤ 0 := by
          apply (norm_eq_iInf_iff_real_inner_le_zero hZcv hproj.1).mp
          apply le_antisymm
          · exact le_ciInf (fun z => hproj.2 z z.property)
          · exact ciInf_le (f := fun w : Z => ‖x 0 - w‖) ⟨0, by rintro _ ⟨w, rfl⟩; exact norm_nonneg _⟩ ⟨_, hproj.1⟩
        have hpyth : ∀ a b c : E, ⟪a - b, c - b⟫_ℝ ≤ 0 →
            ‖b - a‖ ^ 2 + ‖c - b‖ ^ 2 ≤ ‖c - a‖ ^ 2 := by
          intro a b c hh
          have he : c - a = (c - b) - (a - b) := by abel
          have hn := norm_sub_sq_real (c - b) (a - b)
          rw [← he, ← real_inner_comm (c - b) (a - b), norm_sub_rev a b] at hn
          linarith
        have hstep : ∀ n, (∀ z ∈ Z, ⟪x 0 - x n, z - x n⟫_ℝ ≤ 0) →
            ⟪x (n + 1) - x n, x 0 - x n⟫_ℝ ≤ 0 ∧
            x (n + 1) ∈ halfSpace (t n) (η n) ∧
            (∀ z ∈ Z, ⟪x 0 - x (n + 1), z - x (n + 1)⟫_ℝ ≤ 0) := by
          intro n hi
          obtain ⟨hsub, hdelta, hpos, hneg⟩ := hrun n
          by_cases hd : 0 < Δ n
          · obtain ⟨hkl, hx⟩ := hpos hd
            have hfeas : ∀ z ∈ Z, ⟪z - x n, t n⟫_ℝ ≤ -Δ n := by
              intro z hz
              have hh : ⟪z, t n⟫_ℝ ≤ η n := hsub hz
              rw [inner_sub_left, hdelta]
              linarith
            have hg := hgeom (x 0) (x n) (t n) (Δ n) hd
              (by obtain ⟨z, hz⟩ := hZne; exact ⟨z, by rw [real_inner_comm]; exact hi z hz, hfeas z hz⟩)
            dsimp only at hg
            rw [← hkl] at hg
            simp only [Prod.fst, Prod.snd, ← hx] at hg
            refine ⟨hg.1, ?_, ?_⟩
            · change ⟪x (n + 1), t n⟫_ℝ ≤ η n
              have hh := hg.2.1
              rw [inner_sub_left, hdelta] at hh
              linarith
            · intro z hz
              exact hg.2.2 z (by rw [real_inner_comm]; exact hi z hz) (hfeas z hz)
          · have hx := hneg (le_of_not_gt hd)
            rw [hx]
            refine ⟨by simp, ?_, hi⟩
            change ⟪x n, t n⟫_ℝ ≤ η n
            linarith
        have hinv : ∀ n, ∀ z ∈ Z, ⟪x 0 - x n, z - x n⟫_ℝ ≤ 0 := by
          intro n
          induction n with
          | zero => intro z hz; simp
          | succ n ih => exact (hstep n ih).2.2
        have hmem : ∀ n, x (n + 1) ∈ halfSpace (t n) (η n) := fun n => (hstep n (hinv n)).2.1
        have hinc : ∀ n, ‖x n - x 0‖ ^ 2 + ‖x (n + 1) - x n‖ ^ 2 ≤
            ‖x (n + 1) - x 0‖ ^ 2 := by
          intro n
          exact hpyth _ _ _ (by rw [real_inner_comm]; exact (hstep n (hinv n)).1)
        have hbound : ∀ n, ‖x n - x 0‖ ^ 2 + ‖proj Z (x 0) - x n‖ ^ 2 ≤
            ‖proj Z (x 0) - x 0‖ ^ 2 := fun n => hpyth _ _ _ (hinv n _ hproj.1)
        have hi : ∀ n, ‖x n - x 0‖ ≤ ‖x (n + 1) - x 0‖ ∧
            ‖x (n + 1) - x 0‖ ≤ ‖proj Z (x 0) - x 0‖ := by
          intro n
          constructor
          · nlinarith [hinc n, sq_nonneg ‖x (n + 1) - x n‖, norm_nonneg (x n - x 0),
              norm_nonneg (x (n + 1) - x 0)]
          · nlinarith [hbound (n + 1), sq_nonneg ‖proj Z (x 0) - x (n + 1)‖,
              norm_nonneg (x (n + 1) - x 0), norm_nonneg (proj Z (x 0) - x 0)]
        have hsum : ∀ N, ∑ n ∈ Finset.range N, ‖x (n + 1) - x n‖ ^ 2 ≤ ‖x N - x 0‖ ^ 2 := by
          intro N
          induction N with
          | zero => simp
          | succ N ih => rw [Finset.sum_range_succ]; linarith [hinc N]
        have hs : Summable (fun n => ‖x (n + 1) - x n‖ ^ 2) := by
          apply summable_of_sum_range_le (fun n => sq_nonneg _) (c := ‖proj Z (x 0) - x 0‖ ^ 2)
          intro N
          nlinarith [hsum N, hbound N, sq_nonneg ‖proj Z (x 0) - x N‖]
        have hhalf : ∀ n, IsClosed (halfSpace (t n) (η n)) ∧ Convex ℝ (halfSpace (t n) (η n)) := by
          intro n
          constructor
          · exact isClosed_le (by fun_prop) continuous_const
          · intro a ha b hb r s hr hs hrs
            change ⟪r • a + s • b, t n⟫_ℝ ≤ η n
            change ⟪a, t n⟫_ℝ ≤ η n at ha
            change ⟪b, t n⟫_ℝ ≤ η n at hb
            simp only [inner_add_left, real_inner_smul_left]
            calc r * ⟪a, t n⟫_ℝ + s * ⟪b, t n⟫_ℝ ≤ r * η n + s * η n :=
                   add_le_add (mul_le_mul_of_nonneg_left ha hr) (mul_le_mul_of_nonneg_left hb hs)
                 _ = η n := by rw [← add_mul, hrs, one_mul]
        have hhs : Summable (fun n => ‖proj (halfSpace (t n) (η n)) (x n) - x n‖ ^ 2) := by
          apply Summable.of_nonneg_of_le (fun n => sq_nonneg _) _ hs
          intro n
          have hp := hnearest _ ⟨_, hmem n⟩ (hhalf n).1 (hhalf n).2 (x n)
          have hh := hp.2 _ (hmem n)
          rw [norm_sub_rev (x n), norm_sub_rev (x n)] at hh
          exact pow_le_pow_left₀ (norm_nonneg _) hh 2
        refine ⟨hi, ⟨hs, hhs⟩, ?_⟩
        intro hcluster
        have hweak : ∀ (u : ℕ → E) (R : ℝ), (∀ n, ‖u n‖ ≤ R) →
            ∃ y : E, ∃ k : ℕ → ℕ, StrictMono k ∧ WeakTendsto (u ∘ k) y := by
          intro u R hb
          classical
          let S := (Submodule.span ℝ (Set.range u)).topologicalClosure
          have hScl : IsClosed (S : Set E) := Submodule.isClosed_topologicalClosure _
          letI : CompleteSpace S := hScl.completeSpace_coe
          have hSsep : TopologicalSpace.IsSeparable (S : Set E) := by
            exact (Set.countable_range u).isSeparable.span.closure
          letI : TopologicalSpace.SeparableSpace S := hSsep.separableSpace
          have hu : ∀ n, u n ∈ S := by
            intro n
            exact Submodule.le_topologicalClosure _ (Submodule.subset_span (Set.mem_range_self n))
          let us : ℕ → S := fun n => ⟨u n, hu n⟩
          let f : ℕ → WeakDual ℝ S := fun n => (toDual ℝ S (us n)).toWeakDual
          obtain ⟨φ, hφ, k, hk, hlim⟩ := (WeakDual.isSeqCompact_closedBall ℝ S 0 R) (x := f) (by
            intro n
            simpa [f, Metric.mem_closedBall, dist_zero_right, us] using hb n)
          let y : S := (toDual ℝ S).symm φ.toStrongDual
          refine ⟨(y : E), k, hk, ?_⟩
          intro v
          have ht := ((WeakDual.eval_continuous (S.orthogonalProjectionOnto v)).tendsto φ).comp hlim
          have he : φ (S.orthogonalProjectionOnto v) = ⟪(y : E), v⟫_ℝ := by
            rw [← Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left y v]
            exact (toDual_symm_apply (𝕜 := ℝ)).symm
          rw [he] at ht
          convert ht using 1
          ext n
          exact (Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left (us (k n)) v).symm
        have hstrong : ∀ (k : ℕ → ℕ) (y : E), WeakTendsto (x ∘ k) y → y ∈ Z →
            Tendsto (x ∘ k) atTop (𝓝 (proj Z (x 0))) := by
          intro k y hw hy
          have hw' : ∀ v : E, Tendsto (fun n => ⟪x (k n) - x 0, v⟫_ℝ) atTop
              (𝓝 ⟪y - x 0, v⟫_ℝ) := by
            intro v
            simpa only [inner_sub_left, Function.comp_apply] using (hw v).sub tendsto_const_nhds
          have hlim : Tendsto (fun n => 2 * ⟪x (k n) - x 0, y - x 0⟫_ℝ - ‖y - x 0‖ ^ 2)
              atTop (𝓝 (‖y - x 0‖ ^ 2)) := by
            have hh := ((tendsto_const_nhds (x := (2 : ℝ))).mul (hw' (y - x 0))).sub
              (tendsto_const_nhds (x := ‖y - x 0‖ ^ 2))
            convert hh using 1 <;> simp only [real_inner_self_eq_norm_sq] <;> ring
          have hybound : ‖y - x 0‖ ^ 2 ≤ ‖proj Z (x 0) - x 0‖ ^ 2 := by
            apply le_of_tendsto' hlim
            intro n
            have hid := norm_sub_sq_real (x (k n) - x 0) (y - x 0)
            have hb := hbound (k n)
            nlinarith [sq_nonneg ‖proj Z (x 0) - x (k n)‖,
              sq_nonneg ‖(x (k n) - x 0) - (y - x 0)‖]
          have hyproj : y = proj Z (x 0) := by
            have hh := hpyth (x 0) (proj Z (x 0)) y (hprojvar y hy)
            have hn : ‖y - proj Z (x 0)‖ = 0 := by nlinarith [norm_nonneg (y - proj Z (x 0))]
            exact sub_eq_zero.mp (norm_eq_zero.mp hn)
          subst y
          have ht : Tendsto (fun n => ⟪x (k n) - x 0, proj Z (x 0) - x 0⟫_ℝ)
              atTop (𝓝 (‖proj Z (x 0) - x 0‖ ^ 2)) := by
            simpa only [real_inner_self_eq_norm_sq] using hw' (proj Z (x 0) - x 0)
          apply Metric.tendsto_atTop.mpr
          intro ε hε
          have hεsq : 0 < ε ^ 2 / 2 := by positivity
          have hev := ht.eventually (lt_mem_nhds (show
            ‖proj Z (x 0) - x 0‖ ^ 2 - ε ^ 2 / 2 < ‖proj Z (x 0) - x 0‖ ^ 2 by linarith))
          obtain ⟨N, hN⟩ := eventually_atTop.mp hev
          refine ⟨N, ?_⟩
          intro n hn
          have hh := hN n hn
          have hid := norm_sub_sq_real (x (k n) - x 0) (proj Z (x 0) - x 0)
          have he : (x (k n) - x 0) - (proj Z (x 0) - x 0) = x (k n) - proj Z (x 0) := by abel
          rw [he] at hid
          change dist (x (k n)) (proj Z (x 0)) < ε
          rw [dist_eq_norm]
          nlinarith [hbound (k n), sq_nonneg ‖proj Z (x 0) - x (k n)‖,
            norm_nonneg (x (k n) - proj Z (x 0))]
        have hnormbound : ∀ n, ‖x n‖ ≤ ‖proj Z (x 0) - x 0‖ + ‖x 0‖ := by
          intro n
          have hb : ‖x n - x 0‖ ≤ ‖proj Z (x 0) - x 0‖ := by
            nlinarith [hbound n, sq_nonneg ‖proj Z (x 0) - x n‖,
              norm_nonneg (x n - x 0), norm_nonneg (proj Z (x 0) - x 0)]
          calc ‖x n‖ = ‖(x n - x 0) + x 0‖ := by congr 1; abel
               _ ≤ ‖x n - x 0‖ + ‖x 0‖ := norm_add_le _ _
               _ ≤ ‖proj Z (x 0) - x 0‖ + ‖x 0‖ := by linarith only [hb]
        apply tendsto_of_subseq_tendsto
        intro ns hns
        obtain ⟨l, hl, hnl⟩ := strictMono_subseq_of_tendsto_atTop hns
        obtain ⟨y, k, hk, hw⟩ := hweak (fun n => x (ns (l n)))
          (‖proj Z (x 0) - x 0‖ + ‖x 0‖) (fun n => hnormbound _)
        have hmono : StrictMono (fun n => ns (l (k n))) := hnl.comp hk
        have hwy : WeakTendsto (x ∘ (fun n => ns (l (k n)))) y := hw
        have hy : y ∈ Z := hcluster y _ hmono hwy
        exact ⟨fun n => l (k n), hstrong _ y hwy hy⟩
