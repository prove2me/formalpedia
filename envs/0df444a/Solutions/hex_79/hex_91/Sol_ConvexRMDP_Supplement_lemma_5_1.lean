-- Prove2me | solution 1 for ConvexRMDP.Supplement.lemma_5_1
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T01:58:08.181662+00:00
-- url     : https://prove2.me/submissions/a7c400de-c007-4abd-bef2-979c529e7416

import Mathlib
import Definitions.hex_6c.hex_f2.Def_AubinLipschitz_effDom
import Definitions.hex_55.hex_35.Def_ConvexRMDP_Supplement_conj
import Definitions.hex_96.hex_fe.Def_TensorAHPE_IsProperClosedConvex

open ConvexRMDP
open ConvexRMDP.Supplement

/-- **Lemma 5.1 (Theorem 16.4, Rockafellar (1970))** (Grand-Clément & Petrik, arXiv:2209.10187v2,
p.17). Let `f₁, …, f_m : ℝ^S → ℝ ∪ {+∞}` be proper closed convex functions such that
`⋂_{i=1}^m relint(dom(f_i)) ≠ ∅`. Then
`(∑_{i=1}^m f_i)*(y) = inf {∑_{i=1}^m f_i*(y_i) | y₁, …, y_m ∈ ℝ^S, ∑_{i=1}^m y_i = y}` for all `y ∈ ℝ^S`.

**Formalization Note.** Functions into `ℝ ∪ {+∞}` are `EReal`-valued; proper closed convex is
`IsProperClosedConvex`; `relint` is `intrinsicInterior`; the conjugate is `conj`, a supremum over all
of `ℝ^S`. The infimum is taken in `EReal` (as printed: no attainment is claimed). `S` is any finite
index type. -/
theorem solution {S : Type*} [Fintype S] (m : ℕ) (f : Fin m → (S → ℝ) → EReal)
    (hf : ∀ i, TensorAHPE.IsProperClosedConvex (f i))
    (hdom : ∃ p : S → ℝ, ∀ i, p ∈ intrinsicInterior ℝ (AubinLipschitz.effDom (f i)))
    (y : S → ℝ) :
    conj (fun p => ∑ i, f i p) y =
      ⨅ (ys : Fin m → S → ℝ) (_ : ∑ i, ys i = y), ∑ i, conj (f i) (ys i) := by
        classical
        have hcs : ∀ (r : Fin m → ℝ), ((∑ i, r i : ℝ) : EReal) = ∑ i, (r i : EReal) := fun r =>
          map_sum (⟨⟨((↑) : ℝ → EReal), EReal.coe_zero⟩, EReal.coe_add⟩ : ℝ →+ EReal) r Finset.univ
        obtain ⟨p0, hp0⟩ := hdom
        have hp0dom : ∀ i, f i p0 ≠ ⊤ := fun i => intrinsicInterior_subset (hp0 i)
        have hle_of : ∀ (z : S → ℝ) (g : (S → ℝ) → EReal) (p : S → ℝ) (r : ℝ), g p ≤ r →
            ((∑ s, z s * p s - r : ℝ) : EReal) ≤ conj g z := by
          intro z g p r h
          unfold conj
          refine le_iSup_of_le p ?_
          rw [EReal.coe_sub]; exact EReal.sub_le_sub le_rfl h
        apply le_antisymm
        · refine le_iInf₂ fun ys hys => ?_
          apply iSup_le
          intro p
          by_cases h : ∀ i, f i p ≠ ⊤
          · have hr : ∀ i, f i p = ((f i p).toReal : EReal) := fun i =>
              (EReal.coe_toReal (h i) ((hf i).1 p)).symm
            have h1 : ∑ i, f i p = ((∑ i, (f i p).toReal : ℝ) : EReal) := by
              rw [hcs]; exact Finset.sum_congr rfl fun i _ => hr i
            show ((∑ s, y s * p s : ℝ) : EReal) - ∑ i, f i p ≤ _
            rw [h1, ← EReal.coe_sub]
            have h2 : (∑ s, y s * p s - ∑ i, (f i p).toReal)
                = ∑ i, (∑ s, ys i s * p s - (f i p).toReal) := by
              rw [Finset.sum_sub_distrib, Finset.sum_comm]
              congr 1
              refine Finset.sum_congr rfl fun s _ => ?_
              rw [← hys, Finset.sum_apply, Finset.sum_mul]
            rw [h2, hcs]
            exact Finset.sum_le_sum fun i _ => hle_of _ _ p _ (le_of_eq (hr i))
          · push Not at h
            obtain ⟨i, hi⟩ := h
            have h1 : ∑ j, f j p = ⊤ := by
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hi]
              apply EReal.top_add_of_ne_bot
              exact Finset.sum_induction _ (· ≠ ⊥) (fun a b ha hb => EReal.add_ne_bot_iff.2 ⟨ha, hb⟩)
                (by simp) (fun j _ => (hf j).1 p)
            show ((∑ s, y s * p s : ℝ) : EReal) - ∑ i, f i p ≤ _
            rw [h1, EReal.sub_top]; exact bot_le
        · set A := conj (fun p => ∑ i, f i p) y with hA
          by_cases hAtop : A = ⊤
          · rw [hAtop]; exact le_top
          set r0 : Fin m → ℝ := fun i => (f i p0).toReal with hr0
          have hr0le : ∀ i, f i p0 ≤ (r0 i : EReal) := fun i =>
            le_of_eq (EReal.coe_toReal (hp0dom i) ((hf i).1 p0)).symm
          have hAle : ∀ p (r : Fin m → ℝ), (∀ i, f i p ≤ r i) →
              ((∑ s, y s * p s - ∑ i, r i : ℝ) : EReal) ≤ A := by
            intro p r h
            refine hle_of y _ p _ ?_
            rw [hcs]; exact Finset.sum_le_sum fun i _ => h i
          have hAbot : A ≠ ⊥ := ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) (hAle p0 r0 hr0le)
          set α := A.toReal with hα
          have hAα : A = α := (EReal.coe_toReal hAtop hAbot).symm
          have hP : ∀ p (r : Fin m → ℝ), (∀ i, f i p ≤ r i) → ∑ s, y s * p s - ∑ i, r i ≤ α := by
            intro p r h; have := hAle p r h; rw [hAα] at this; exact_mod_cast this
          suffices hz : ∃ z : Fin m → S → ℝ, ∑ i, z i = y ∧ ∑ i, conj (f i) (z i) ≤ α by
            obtain ⟨z, hz1, hz2⟩ := hz
            rw [hAα]; exact iInf₂_le_of_le z hz1 hz2
          have hrel : ∀ i, (∀ q, f i q ≠ ⊤ →
              q - p0 ∈ (affineSpan ℝ (AubinLipschitz.effDom (f i))).direction) ∧
              ∃ ε > 0, ∀ v ∈ (affineSpan ℝ (AubinLipschitz.effDom (f i))).direction,
                ‖v‖ < ε → f i (v + p0) ≠ ⊤ := by
            intro i
            have hp0A : p0 ∈ affineSpan ℝ (AubinLipschitz.effDom (f i)) :=
              subset_affineSpan ℝ _ (intrinsicInterior_subset (hp0 i))
            refine ⟨fun q hq => AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ _ hq) hp0A, ?_⟩
            obtain ⟨w, hw, hwp⟩ := mem_intrinsicInterior.1 (hp0 i)
            rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hw
            obtain ⟨ε, hε, hball⟩ := hw
            refine ⟨ε, hε, fun v hv hvε => ?_⟩
            have hmem : v +ᵥ p0 ∈ affineSpan ℝ (AubinLipschitz.effDom (f i)) :=
              AffineSubspace.vadd_mem_of_mem_direction hv hp0A
            have := hball (show (⟨v +ᵥ p0, hmem⟩ : affineSpan ℝ _) ∈ Metric.ball w ε from by
              rw [Metric.mem_ball, Subtype.dist_eq, hwp]; simpa [dist_eq_norm] using hvε)
            exact this
          set γ : ℝ := ∑ i, r0 i - ∑ s, y s * p0 s + 1 with hγ
          let K : Set ((Fin m → S → ℝ) × ℝ) := {k | ∃ q : Fin m → S → ℝ, ∃ x : S → ℝ, ∃ r : Fin m → ℝ,
            (∀ i, f i (q i) ≤ (r i : EReal)) ∧ k.1 = q - (fun _ => x) ∧
              ∑ i, r i - ∑ s, y s * x s - γ < k.2}
          have hKconv : Convex ℝ K := by
            rw [convex_iff_forall_pos]
            rintro k ⟨q, x, r, hr, hk1, hk2⟩ k' ⟨q', x', r', hr', hk1', hk2'⟩ a b ha hb hab
            refine ⟨a • q + b • q', a • x + b • x', a • r + b • r', fun i => ?_, ?_, ?_⟩
            · have := (hf i).2.2.2
                (show (q i, r i) ∈ {p : (S → ℝ) × ℝ | f i p.1 ≤ (p.2 : EReal)} from hr i)
                (show (q' i, r' i) ∈ {p : (S → ℝ) × ℝ | f i p.1 ≤ (p.2 : EReal)} from hr' i)
                ha.le hb.le hab
              simpa using this
            · simp only [Prod.fst_add, Prod.smul_fst, hk1, hk1']
              ext i s; simp; ring
            · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, Pi.add_apply, Pi.smul_apply]
              have e1 : ∑ i, (a * r i + b * r' i) = a * ∑ i, r i + b * ∑ i, r' i := by
                rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
              have e2 : ∑ s, y s * (a * x s + b * x' s)
                  = a * ∑ s, y s * x s + b * ∑ s, y s * x' s := by
                rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun s _ => ?_; ring
              rw [e1, e2]
              have h1 := mul_lt_mul_of_pos_left hk2 ha
              have h2 := mul_lt_mul_of_pos_left hk2' hb
              have h3 : γ = a * γ + b * γ := by rw [← add_mul, hab, one_mul]
              linarith
          have hmemK : ∀ (q : Fin m → S → ℝ) (x : S → ℝ) (r : Fin m → ℝ) (t : ℝ),
              (∀ i, f i (q i) ≤ (r i : EReal)) → ∑ i, r i - ∑ s, y s * x s - γ < t →
              ((q - fun _ => x, t) : (Fin m → S → ℝ) × ℝ) ∈ K :=
            fun q x r t h1 h2 => ⟨q, x, r, h1, rfl, h2⟩
          have hDp0 : ∀ t : ℝ, -1 < t → (((0 : Fin m → S → ℝ), t) : (Fin m → S → ℝ) × ℝ) ∈ K := by
            intro t ht
            have := hmemK (fun _ => p0) p0 r0 t (fun i => hr0le i) (by rw [hγ]; linarith)
            simpa using this
          have hptK : (((0 : Fin m → S → ℝ), -α - γ) : (Fin m → S → ℝ) × ℝ) ∉ K := by
            rintro ⟨q, x, r, hr, hk1, hk2⟩
            have hk1' : (0 : Fin m → S → ℝ) = q - fun _ => x := hk1
            have hq : q = fun _ => x := sub_eq_zero.1 hk1'.symm
            subst hq
            have := hP x r hr
            have hk2' : ∑ i, r i - ∑ s, y s * x s - γ < -α - γ := hk2
            linarith
          set W := Submodule.span ℝ K with hW
          have h01 : (((0 : Fin m → S → ℝ), (1:ℝ)) : (Fin m → S → ℝ) × ℝ) ∈ W :=
            Submodule.subset_span (hDp0 1 (by norm_num))
          have h00 : (0 : (Fin m → S → ℝ) × ℝ) ∈ K := hDp0 0 (by norm_num)
          let K' : Set W := (↑) ⁻¹' K
          have hK'conv : Convex ℝ K' := hKconv.linear_preimage W.subtype
          have h0K' : (0 : W) ∈ K' := h00
          have hint : (interior K').Nonempty := by
            rw [hK'conv.interior_nonempty_iff_affineSpan_eq_top,
              AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty ℝ W W ⟨0, h0K'⟩, eq_top_iff]
            calc (⊤ : Submodule ℝ W) = Submodule.span ℝ K' := Submodule.span_span_coe_preimage.symm
              _ ≤ vectorSpan ℝ K' := by
                rw [vectorSpan_def]
                apply Submodule.span_mono
                intro k hk
                exact ⟨k, hk, 0, h0K', by simp⟩
          have hptW : (((0 : Fin m → S → ℝ), -α - γ) : (Fin m → S → ℝ) × ℝ) ∈ W := by
            have := W.smul_mem (-α - γ) h01
            simpa using this
          let pt : W := ⟨_, hptW⟩
          have hdisj : Disjoint (interior K') {pt} :=
            Set.disjoint_singleton_right.2 (fun h => by have h' := interior_subset h; exact hptK h')
          obtain ⟨φ, u, hφ0, hφK, hφpt⟩ := geometric_hahn_banach_of_nonempty_interior hK'conv
            (convex_singleton pt) hdisj hint (Set.singleton_nonempty _)
          obtain ⟨g, hg⟩ := LinearMap.exists_extend (φ : W →ₗ[ℝ] ℝ)
          have hgφ : ∀ w : W, g w = φ w := fun w => LinearMap.congr_fun hg w
          have hgK : ∀ k ∈ K, g k ≤ u := fun k hk => by
            have := hφK ⟨k, Submodule.subset_span hk⟩ hk
            rw [← hgφ] at this; exact this
          have hgpt : u ≤ g ((0 : Fin m → S → ℝ), -α - γ) := by
            have := hφpt pt rfl
            rw [← hgφ] at this; exact this
          set L : (Fin m → S → ℝ) →ₗ[ℝ] ℝ := g.comp (LinearMap.inl ℝ _ ℝ) with hL
          set sg : ℝ := g ((0 : Fin m → S → ℝ), (1:ℝ)) with hsg
          have hgdec : ∀ w t, g (w, t) = L w + t * sg := by
            intro w t
            have : ((w, t) : (Fin m → S → ℝ) × ℝ) = (w, 0) + t • ((0 : Fin m → S → ℝ), (1:ℝ)) := by
              simp
            rw [this, map_add, map_smul, smul_eq_mul]; rfl
          set Li : Fin m → (S → ℝ) →ₗ[ℝ] ℝ := fun i => L.comp (LinearMap.single ℝ (fun _ => S → ℝ) i)
            with hLi
          have hLsum : ∀ q, L q = ∑ i, Li i (q i) := by
            intro q
            conv_lhs => rw [← Finset.univ_sum_single q]
            rw [map_sum]; rfl
          have hLD : ∀ x : S → ℝ, L (fun _ => x) = ∑ i, Li i x := fun x => hLsum _
          have hmain : ∀ (q : Fin m → S → ℝ) (x : S → ℝ) (r : Fin m → ℝ), (∀ i, f i (q i) ≤ (r i : EReal)) → ∀ t,
              ∑ i, r i - ∑ s, y s * x s - γ < t → L q - L (fun _ => x) + t * sg ≤ (-α - γ) * sg := by
            intro q x r hr t ht
            have h1 := hgK _ (hmemK q x r t hr ht)
            rw [hgdec, map_sub] at h1
            rw [hgdec, map_zero, zero_add] at hgpt
            linarith
          have hsg_le : sg ≤ 0 := by
            by_contra hpos; push Not at hpos
            have := hmain (fun _ => p0) p0 r0 hr0le (|α + γ| + 1)
              (by rw [hγ]; have := abs_nonneg (α+γ); linarith)
            rw [sub_self] at this
            have h2 : (|α+γ|+1) * sg ≤ (-α-γ) * sg := by linarith
            have h3 := le_of_mul_le_mul_right h2 hpos
            have := neg_abs_le (α + γ); linarith
          have hsg_ne : sg ≠ 0 := by
            intro h0
            have hb : ∀ (q : Fin m → S → ℝ) (x : S → ℝ) (r : Fin m → ℝ), (∀ i, f i (q i) ≤ (r i : EReal)) → L q - L (fun _ => x) ≤ 0 := by
              intro q x r hr
              have := hmain q x r hr (∑ i, r i - ∑ s, y s * x s - γ + 1) (by linarith)
              rw [h0] at this; simpa using this
            have hLD0 : ∀ v : S → ℝ, L (fun _ => v) = 0 := by
              intro v
              have h1 := hb (fun _ => p0) (p0 + v) r0 hr0le
              have h2 := hb (fun _ => p0) (p0 - v) r0 hr0le
              have e1 : L (fun _ => p0 + v) = L (fun _ => p0) + L (fun _ => v) := by rw [← map_add]; rfl
              have e2 : L (fun _ => p0 - v) = L (fun _ => p0) - L (fun _ => v) := by rw [← map_sub]; rfl
              linarith
            have hLiV : ∀ i, ∀ v ∈ (affineSpan ℝ (AubinLipschitz.effDom (f i))).direction,
                Li i v = 0 := by
              intro i v hv
              obtain ⟨ε, hε, hball⟩ := (hrel i).2
              have key : ∀ w ∈ (affineSpan ℝ (AubinLipschitz.effDom (f i))).direction,
                  ‖w‖ < ε → Li i w ≤ 0 := by
                intro w hw hwε
                have hfin := hball w hw hwε
                have hr : ∀ j, f j (Function.update (fun _ => p0) i (w + p0) j)
                    ≤ ((Function.update r0 i (f i (w + p0)).toReal j : ℝ) : EReal) := by
                  intro j
                  by_cases hj : j = i
                  · subst hj; simp only [Function.update_self]
                    exact le_of_eq (EReal.coe_toReal hfin ((hf j).1 _)).symm
                  · simp only [Function.update_of_ne hj]; exact hr0le j
                have := hb _ p0 _ hr
                have hq : Function.update (fun _ => p0) i (w + p0) = (fun _ => p0) + Pi.single i w := by
                  ext j s; by_cases hj : j = i
                  · subst hj; simp; ring
                  · simp [hj]
                rw [hq, map_add] at this
                have : L (Pi.single i w) = Li i w := rfl
                linarith
              set c : ℝ := ε / (2 * (‖v‖ + 1)) with hc
              have hcpos : 0 < c := by positivity
              have hcv : ‖c • v‖ < ε := by
                rw [norm_smul, Real.norm_eq_abs, abs_of_pos hcpos, hc,
                  div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
                nlinarith [norm_nonneg v]
              have h1 := key (c • v) (Submodule.smul_mem _ c hv) hcv
              have h2 := key (-(c • v)) (Submodule.neg_mem _ (Submodule.smul_mem _ c hv))
                (by rwa [norm_neg])
              rw [map_neg, map_smul, smul_eq_mul] at h2
              rw [map_smul, smul_eq_mul] at h1
              have : c * Li i v = 0 := by linarith
              rcases mul_eq_zero.1 this with h | h
              · linarith
              · exact h
            apply hφ0
            ext w
            rw [← hgφ]
            have hWk : W ≤ LinearMap.ker g := by
              rw [hW, Submodule.span_le]
              rintro k ⟨q, x, r, hr, hk1, hk2⟩
              show g k = 0
              rw [show k = (k.1, k.2) from rfl, hgdec, h0, hk1, map_sub, hLD0, hLsum]
              simp only [mul_zero, add_zero, sub_zero]
              rw [show ∑ i, Li i (q i) = ∑ i, Li i (q i - p0) + ∑ i, Li i p0 by
                rw [← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [← map_add, sub_add_cancel], ← hLD, hLD0, add_zero]
              refine Finset.sum_eq_zero fun i _ => ?_
              exact hLiV i _ ((hrel i).1 _ (ne_top_of_le_ne_top (EReal.coe_ne_top _) (hr i)))
            have := hWk w.2
            simpa using this
          have hσ : 0 < -sg := by
            rcases lt_or_eq_of_le hsg_le with h | h
            · linarith
            · exact absurd h hsg_ne
          set z : Fin m → S → ℝ := fun i s => Li i (fun j => if s = j then 1 else 0) / (-sg) with hz
          have hLiz : ∀ i v, Li i v = (-sg) * ∑ s, z i s * v s := by
            intro i v
            rw [LinearMap.pi_apply_eq_sum_univ (Li i) v, Finset.mul_sum]
            refine Finset.sum_congr rfl fun s _ => ?_
            simp only [hz, smul_eq_mul]; field_simp
          have hmain4 : ∀ (q : Fin m → S → ℝ) (x : S → ℝ) (r : Fin m → ℝ),
              (∀ i, f i (q i) ≤ (r i : EReal)) →
              ∑ i, (∑ s, z i s * q i s - r i) + ∑ s, y s * x s - ∑ i, ∑ s, z i s * x s ≤ α := by
            intro q x r hr
            have h1 : L q - L (fun _ => x) - (-sg) * (∑ i, r i - ∑ s, y s * x s) ≤ (-sg) * α := by
              apply le_of_forall_pos_le_add
              intro ε hε
              have hh := hmain q x r hr (∑ i, r i - ∑ s, y s * x s - γ + ε / (-sg))
                (by have := div_pos hε hσ; linarith)
              have e : ε / (-sg) * sg = -ε := by field_simp
              have e' : (∑ i, r i - ∑ s, y s * x s - γ + ε / (-sg)) * sg
                  = (∑ i, r i - ∑ s, y s * x s) * sg - γ * sg - ε := by rw [add_mul, e]; ring
              rw [e'] at hh
              linarith
            have e2 : L q - L (fun _ => x) - (-sg) * (∑ i, r i - ∑ s, y s * x s)
                = (-sg) * (∑ i, (∑ s, z i s * q i s - r i) + ∑ s, y s * x s
                    - ∑ i, ∑ s, z i s * x s) := by
              rw [hLD, hLsum]; simp only [hLiz]
              rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib]; ring
            rw [e2] at h1
            exact le_of_mul_le_mul_left h1 hσ
          have hsum : ∑ i, z i = y := by
            funext s
            rw [Finset.sum_apply]
            set C := α - ∑ i, (∑ s', z i s' * p0 s' - r0 i) with hC
            have hc : ∀ c : ℝ, c * (y s - ∑ i, z i s) ≤ C := by
              intro c
              have := hmain4 (fun _ => p0) (Pi.single s c) r0 hr0le
              simp only [Pi.single_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
                if_true] at this
              have e : ∑ i, z i s * c = c * ∑ i, z i s := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_; ring
              rw [e] at this
              rw [hC]; nlinarith
            by_contra hne
            have hd : y s - ∑ i, z i s ≠ 0 := sub_ne_zero.2 (Ne.symm hne)
            have := hc ((|C| + 1) / (y s - ∑ i, z i s))
            rw [div_mul_cancel₀ _ hd] at this
            linarith [le_abs_self C]
          have hsplit : ∀ (i : Fin m) (F F' : Fin m → ℝ), (∀ j, j ≠ i → F j = F' j) →
              ∑ j, F j - ∑ j, F' j = F i - F' i := by
            intro i F F' h
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
              ← Finset.add_sum_erase _ F' (Finset.mem_univ i),
              Finset.sum_congr rfl fun j hj => h j (Finset.ne_of_mem_erase hj)]
            ring
          have hcj : ∀ i, ∀ p, ((∑ s, z i s * p s : ℝ) : EReal) - f i p ≤
              ((α - ∑ j, (∑ s, z j s * p0 s - r0 j) + (∑ s, z i s * p0 s - r0 i) : ℝ) : EReal) := by
            intro i p
            by_cases hp : f i p = ⊤
            · rw [hp, EReal.sub_top]; exact bot_le
            · have hρ : f i p = ((f i p).toReal : EReal) := (EReal.coe_toReal hp ((hf i).1 p)).symm
              rw [hρ, ← EReal.coe_sub, EReal.coe_le_coe_iff]
              have hr : ∀ j, f j (Function.update (fun _ => p0) i p j)
                    ≤ ((Function.update r0 i (f i p).toReal j : ℝ) : EReal) := by
                intro j
                by_cases hj : j = i
                · subst hj; simp only [Function.update_self]; exact le_of_eq hρ
                · simp only [Function.update_of_ne hj]; exact hr0le j
              have h4 := hmain4 _ 0 _ hr
              simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero, sub_zero] at h4
              have h5 := hsplit i (fun j => ∑ s, z j s * Function.update (fun _ => p0) i p j s -
                  Function.update r0 i (f i p).toReal j) (fun j => ∑ s, z j s * p0 s - r0 j) (by
                intro j hj; simp only [Function.update_of_ne hj])
              simp only [Function.update_self] at h5
              linarith
          have hcfin : ∀ i, conj (f i) (z i) ≠ ⊤ ∧ conj (f i) (z i) ≠ ⊥ := fun i =>
            ⟨ne_top_of_le_ne_top (EReal.coe_ne_top _) (iSup_le (hcj i)),
              ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) (hle_of (z i) (f i) p0 (r0 i) (hr0le i))⟩
          obtain ⟨c, hc⟩ : ∃ c : Fin m → ℝ, ∀ i, conj (f i) (z i) = c i :=
            ⟨fun i => (conj (f i) (z i)).toReal, fun i =>
              (EReal.coe_toReal (hcfin i).1 (hcfin i).2).symm⟩
          refine ⟨z, hsum, ?_⟩
          rw [Finset.sum_congr rfl fun i _ => hc i, ← hcs, EReal.coe_le_coe_iff]
          apply le_of_forall_pos_le_add
          intro ε hε
          have hm : (0:ℝ) < m + 1 := by positivity
          have hpick : ∀ i, ∃ p : S → ℝ, ∃ ρ : ℝ, f i p ≤ (ρ : EReal) ∧
              c i - ε / (m+1) ≤ ∑ s, z i s * p s - ρ := by
            intro i
            have hlt : ((c i - ε / (m+1) : ℝ) : EReal) < conj (f i) (z i) := by
              rw [hc i, EReal.coe_lt_coe_iff]; linarith [div_pos hε hm]
            unfold conj at hlt
            obtain ⟨p, hp⟩ := lt_iSup_iff.1 hlt
            have hpt : f i p ≠ ⊤ := by
              intro h; rw [h, EReal.sub_top] at hp; exact not_lt_bot hp
            refine ⟨p, (f i p).toReal, le_of_eq (EReal.coe_toReal hpt ((hf i).1 p)).symm, ?_⟩
            rw [← EReal.coe_toReal hpt ((hf i).1 p), ← EReal.coe_sub, EReal.coe_lt_coe_iff] at hp
            exact hp.le
          choose P ρ hPρ hP2 using hpick
          have h4 := hmain4 P 0 ρ hPρ
          simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero, sub_zero] at h4
          have h3 : ∑ i, (c i - ε / (m+1)) ≤ ∑ i, (∑ s, z i s * P i s - ρ i) :=
            Finset.sum_le_sum fun i _ => hP2 i
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul] at h3
          have h6 : (m:ℝ) * (ε / (m+1)) ≤ ε := by
            rw [mul_div_assoc', div_le_iff₀ hm]; nlinarith
          linarith
