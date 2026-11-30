-- Prove2me | solution 1 for DualityStability.StrongDuality.Supplement.theorem_2
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:24:20.944602+00:00
-- url     : https://prove2.me/submissions/9fb26692-f269-40dd-a6ac-d25638614893

import Definitions.hex_dc.hex_c1.Def_DualityStability_StrongDuality_Supplement_StronglyConsistent

open DualityStability
open DualityStability.StrongDuality
open DualityStability.StrongDuality.Supplement

open DualityStability.StrongDuality

variable {E E' F F' : Type*}
  [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [T2Space E]
  [TopologicalSpace E'] [AddCommGroup E'] [Module ℝ E']
  [IsTopologicalAddGroup E'] [ContinuousSMul ℝ E'] [LocallyConvexSpace ℝ E'] [T2Space E']
  [TopologicalSpace F] [AddCommGroup F] [Module ℝ F]
  [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] [LocallyConvexSpace ℝ F] [T2Space F]
  [TopologicalSpace F'] [AddCommGroup F'] [Module ℝ F']
  [IsTopologicalAddGroup F'] [ContinuousSMul ℝ F'] [LocallyConvexSpace ℝ F'] [T2Space F']

/-- Theorem 2, p. 177: if `E` and `F` are finite-dimensional and (P) is strongly
consistent, then (P) is stably set. -/
theorem solution [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (p : Program E E' F F') (hsc : StronglyConsistent p) :
    StablySet p.h := by
      classical
      obtain ⟨x0, hx0C, hy0D⟩ := hsc
      have hx0C' : x0 ∈ effDomF p := intrinsicInterior_subset hx0C
      have hy0D' : p.A x0 ∈ effDomG p := intrinsicInterior_subset hy0D
      have hfx0 : p.f x0 < ⊤ := hx0C'
      have hgy0 : ⊥ < p.g (p.A x0) := hy0D'
      obtain ⟨a0, ha0⟩ : ∃ a : ℝ, p.f x0 = a :=
        ⟨(p.f x0).toReal, (EReal.coe_toReal hfx0.ne (p.f_no_neg_inf x0)).symm⟩
      obtain ⟨b0, hb0⟩ : ∃ b : ℝ, p.g (p.A x0) = b :=
        ⟨(p.g (p.A x0)).toReal, (EReal.coe_toReal (p.g_no_pos_inf _) hgy0.ne').symm⟩
      -- relative interior neighbourhoods
      have riC : ∃ u ∈ nhds x0, ∀ w ∈ affineSpan ℝ (effDomF p), w ∈ u → w ∈ effDomF p := by
        have h := hx0C
        rw [mem_intrinsicInterior] at h
        obtain ⟨y, hy, rfl⟩ := h
        rw [mem_interior_iff_mem_nhds, mem_nhds_subtype] at hy
        obtain ⟨u, hu, hsub⟩ := hy
        exact ⟨u, hu, fun w hw hwu =>
          hsub (show (⟨w, hw⟩ : affineSpan ℝ (effDomF p)) ∈ Subtype.val ⁻¹' u from hwu)⟩
      have riD : ∃ u ∈ nhds (p.A x0), ∀ w ∈ affineSpan ℝ (effDomG p), w ∈ u → w ∈ effDomG p := by
        have h := hy0D
        rw [mem_intrinsicInterior] at h
        obtain ⟨y, hy, hyx⟩ := h
        rw [mem_interior_iff_mem_nhds, mem_nhds_subtype] at hy
        obtain ⟨u, hu, hsub⟩ := hy
        rw [hyx] at hu
        exact ⟨u, hu, fun w hw hwu =>
          hsub (show (⟨w, hw⟩ : affineSpan ℝ (effDomG p)) ∈ Subtype.val ⁻¹' u from hwu)⟩
      set LC := (affineSpan ℝ (effDomF p)).direction with hLC
      set LD := (affineSpan ℝ (effDomG p)).direction with hLD
      set L : Submodule ℝ F := LC.map (p.A : E →ₗ[ℝ] F) ⊔ LD with hL
      have hmemL : ∀ x ∈ effDomF p, ∀ y ∈ effDomG p, p.A x - y ∈ L := by
        intro x hx y hy
        have h1 : x - x0 ∈ LC := AffineSubspace.vsub_mem_direction
          (subset_affineSpan ℝ _ hx) (subset_affineSpan ℝ _ hx0C')
        have h2 : p.A x0 - y ∈ LD := AffineSubspace.vsub_mem_direction
          (subset_affineSpan ℝ _ hy0D') (subset_affineSpan ℝ _ hy)
        have : p.A x - y = p.A (x - x0) + (p.A x0 - y) := by rw [map_sub]; abel
        rw [this]
        exact Submodule.add_mem_sup (Submodule.mem_map_of_mem h1) h2
      -- the convex family W K
      set W : ℝ → Set F := fun K =>
        {w | ∃ x : E, ∃ α β : ℝ, p.f x ≤ α ∧ -p.g (p.A x + w) ≤ β ∧ α + β ≤ K} with hW
      have hfc : Convex ℝ {q : E × ℝ | p.f q.1 ≤ q.2} := p.f_convex
      have hgc : Convex ℝ {q : F × ℝ | -p.g q.1 ≤ q.2} := p.g_concave
      have hWconv : ∀ K, Convex ℝ (W K) := by
        intro K w1 hw1 w2 hw2 a b ha hb hab
        obtain ⟨x1, α1, β1, hf1, hg1, hK1⟩ := hw1
        obtain ⟨x2, α2, β2, hf2, hg2, hK2⟩ := hw2
        refine ⟨a • x1 + b • x2, a*α1 + b*α2, a*β1 + b*β2, ?_, ?_, ?_⟩
        · have := hfc (show (x1, α1) ∈ {q : E × ℝ | p.f q.1 ≤ q.2} from hf1)
            (show (x2, α2) ∈ {q : E × ℝ | p.f q.1 ≤ q.2} from hf2) ha hb hab
          simpa using this
        · have := hgc (show (p.A x1 + w1, β1) ∈ {q : F × ℝ | -p.g q.1 ≤ q.2} from hg1)
            (show (p.A x2 + w2, β2) ∈ {q : F × ℝ | -p.g q.1 ≤ q.2} from hg2) ha hb hab
          have heq : a • (p.A x1 + w1) + b • (p.A x2 + w2)
              = p.A (a • x1 + b • x2) + (a • w1 + b • w2) := by
            rw [map_add, map_smul, map_smul]; module
          simp only [Set.mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at this
          rwa [heq] at this
        · have hKK : a * K + b * K = K := by rw [← add_mul, hab, one_mul]
          nlinarith [mul_le_mul_of_nonneg_left hK1 ha, mul_le_mul_of_nonneg_left hK2 hb]
      have hWmono : ∀ K K', K ≤ K' → W K ⊆ W K' := by
        rintro K K' hKK w ⟨x, α, β, h1, h2, h3⟩
        exact ⟨x, α, β, h1, h2, h3.trans hKK⟩
      have hW0 : (0:F) ∈ W (a0 + -b0) := by
        refine ⟨x0, a0, -b0, ha0.le, ?_, le_rfl⟩
        rw [add_zero, hb0]; rfl
      have hWabs : ∀ l ∈ L, ∃ K : ℝ, ∃ t > (0:ℝ), t • l ∈ W K := by
        intro l hl
        obtain ⟨y, hy, v, hv, rfl⟩ := Submodule.mem_sup.mp hl
        obtain ⟨a, ha, rfl⟩ := Submodule.mem_map.mp hy
        obtain ⟨uC, huC, hC'⟩ := riC
        obtain ⟨uD, huD, hD'⟩ := riD
        have e1 : ∀ᶠ t in nhdsWithin (0:ℝ) (Set.Ioi 0), x0 - t • a ∈ uC := by
          have hc : Continuous fun t : ℝ => x0 - t • a := by fun_prop
          have := hc.tendsto 0
          simp only [zero_smul, sub_zero] at this
          exact nhdsWithin_le_nhds (this huC)
        have e2 : ∀ᶠ t in nhdsWithin (0:ℝ) (Set.Ioi 0), p.A x0 + t • v ∈ uD := by
          have hc : Continuous fun t : ℝ => p.A x0 + t • v := by fun_prop
          have := hc.tendsto 0
          simp only [zero_smul, add_zero] at this
          exact nhdsWithin_le_nhds (this huD)
        obtain ⟨t, ⟨h1, h2⟩, ht⟩ := ((e1.and e2).and self_mem_nhdsWithin).exists
        have hxC : x0 - t • a ∈ effDomF p := by
          refine hC' _ ?_ h1
          have := AffineSubspace.vadd_mem_of_mem_direction (LC.neg_mem (LC.smul_mem t ha))
            (subset_affineSpan ℝ _ hx0C')
          rwa [vadd_eq_add, neg_add_eq_sub] at this
        have hyD : p.A x0 + t • v ∈ effDomG p := by
          refine hD' _ ?_ h2
          have := AffineSubspace.vadd_mem_of_mem_direction (LD.smul_mem t hv)
            (subset_affineSpan ℝ _ hy0D')
          rwa [vadd_eq_add, add_comm] at this
        have hxC' : p.f (x0 - t • a) < ⊤ := hxC
        have hyD' : ⊥ < p.g (p.A x0 + t • v) := hyD
        obtain ⟨α, hα⟩ : ∃ c : ℝ, p.f (x0 - t • a) = c :=
          ⟨_, (EReal.coe_toReal hxC'.ne (p.f_no_neg_inf _)).symm⟩
        obtain ⟨β, hβ⟩ : ∃ b : ℝ, p.g (p.A x0 + t • v) = b :=
          ⟨_, (EReal.coe_toReal (p.g_no_pos_inf _) hyD'.ne').symm⟩
        refine ⟨α + -β, t, ht, x0 - t • a, α, -β, hα.le, ?_, le_rfl⟩
        have : p.A (x0 - t • a) + t • ((p.A : E →ₗ[ℝ] F) a + v) = p.A x0 + t • v := by
          simp only [map_sub, map_smul, smul_add, ContinuousLinearMap.coe_coe]; abel
        rw [this, hβ]; rfl
      -- finite-dimensional uniformity
      have FD : ∀ (Wk : ℝ → Set F), (∀ K, Convex ℝ (Wk K)) → (∀ K K', K ≤ K' → Wk K ⊆ Wk K') →
          (∃ K0, (0:F) ∈ Wk K0) → (∀ l ∈ L, ∃ K : ℝ, ∃ t > (0:ℝ), t • l ∈ Wk K) →
          ∃ K : ℝ, ∃ U ∈ nhds (0:F), ∀ z ∈ U, z ∈ L → z ∈ Wk K := by
        rintro Wk hconv hmono ⟨K0, hK0⟩ habs
        set m := Module.finrank ℝ L with hm_def
        let b := Module.finBasis ℝ L
        choose Kp tp htp hp using fun i : Fin m => habs (b i) (b i).2
        choose Kn tn htn hn using fun i : Fin m => habs (-(b i : F)) (L.neg_mem (b i).2)
        obtain ⟨K1, hK1⟩ := Finite.exists_le Kp
        obtain ⟨K2, hK2⟩ := Finite.exists_le Kn
        set K := max K0 (max K1 K2) with hK
        have h0K : (0:F) ∈ Wk K := hmono _ _ (le_max_left _ _) hK0
        have hpK : ∀ i, tp i • (b i : F) ∈ Wk K := fun i =>
          hmono _ _ (le_max_of_le_right (le_max_of_le_left (hK1 i))) (hp i)
        have hnK : ∀ i, tn i • (-(b i : F)) ∈ Wk K := fun i =>
          hmono _ _ (le_max_of_le_right (le_max_of_le_right (hK2 i))) (hn i)
        have hev : ∀ᶠ s in nhdsWithin (0:ℝ) (Set.Ioi 0), ∀ i, s < tp i ∧ s < tn i := by
          rw [Filter.eventually_all]; intro i
          exact nhdsWithin_le_nhds ((eventually_lt_nhds (htp i)).and (eventually_lt_nhds (htn i)))
        obtain ⟨τ, hτ, hτpos⟩ := (hev.and self_mem_nhdsWithin).exists
        have hτpos' : (0:ℝ) < τ := hτpos
        have hseg : ∀ i, ∀ c : ℝ, |c| ≤ τ → c • (b i : F) ∈ Wk K := by
          intro i c hc
          rcases le_or_gt 0 c with hc0 | hc0
          · have hcle : c ≤ tp i := by have := (hτ i).1; rw [abs_of_nonneg hc0] at hc; linarith
            have := (hconv K).smul_mem_of_zero_mem h0K (hpK i)
              (t := c / tp i) ⟨div_nonneg hc0 (htp i).le, (div_le_one (htp i)).mpr hcle⟩
            rwa [smul_smul, div_mul_cancel₀ _ (htp i).ne'] at this
          · have hcle : -c ≤ tn i := by have := (hτ i).2; rw [abs_of_neg hc0] at hc; linarith
            have := (hconv K).smul_mem_of_zero_mem h0K (hnK i)
              (t := -c / tn i) ⟨div_nonneg (by linarith) (htn i).le, (div_le_one (htn i)).mpr hcle⟩
            rwa [smul_smul, div_mul_cancel₀ _ (htn i).ne', smul_neg, ← neg_smul, neg_neg] at this
        rcases Nat.eq_zero_or_pos m with hm | hm
        · refine ⟨K, Set.univ, Filter.univ_mem, fun z _ hz => ?_⟩
          have hL0 : L = ⊥ := Submodule.finrank_eq_zero.mp hm
          rw [hL0, Submodule.mem_bot] at hz
          rw [hz]; exact h0K
        · have hmpos : (0:ℝ) < m := Nat.cast_pos.mpr hm
          set δ := τ / m with hδ_def
          have hδ : 0 < δ := div_pos hτpos' hmpos
          have hU : ∀ᶠ w in nhds (0:L), ∀ i, |b.coord i w| < δ := by
            rw [Filter.eventually_all]; intro i
            have hc : Continuous (b.coord i) := LinearMap.continuous_of_finiteDimensional _
            have := (continuous_abs.comp hc).tendsto 0
            rw [Function.comp_apply, map_zero, abs_zero] at this
            exact this.eventually (eventually_lt_nhds hδ)
          rw [nhds_subtype, Filter.eventually_comap] at hU
          simp only [Submodule.coe_zero] at hU
          refine ⟨K, _, hU, fun z hz hzL => ?_⟩
          have hc := hz ⟨z, hzL⟩ rfl
          have hsum := congrArg Subtype.val (b.sum_repr ⟨z, hzL⟩)
          simp only [Submodule.coe_sum, Submodule.coe_smul] at hsum
          have hz' : z = ∑ i : Fin m, (1/(m:ℝ)) • (((m:ℝ) * b.repr ⟨z, hzL⟩ i) • (b i : F)) := by
            refine hsum.symm.trans ?_
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [smul_smul, ← mul_assoc, one_div, inv_mul_cancel₀ hmpos.ne', one_mul]
          rw [hz']
          apply (hconv K).sum_mem
          · intro i _; positivity
          · simp [Finset.card_univ]
            field_simp
          · intro i _
            apply hseg
            have := hc i
            rw [Module.Basis.coord_apply] at this
            rw [abs_mul, abs_of_pos hmpos]
            calc (m:ℝ) * |b.repr ⟨z, hzL⟩ i| ≤ m * δ := by
                  exact mul_le_mul_of_nonneg_left this.le hmpos.le
              _ = τ := by rw [hδ_def]; field_simp
      obtain ⟨K, U, hUn, hUW⟩ := FD W hWconv hWmono ⟨_, hW0⟩ hWabs
      constructor
      · have : p.h 0 ≤ p.primalAt 0 x0 := iInf_le _ _
        refine lt_of_le_of_lt this ?_
        simp only [Program.primalAt, sub_zero, ha0, hb0]
        rw [← EReal.coe_sub]; exact EReal.coe_lt_top _
      · rintro ⟨r, hr0, hU⟩
        obtain ⟨z, hzU, hz⟩ := hU U hUn (K - r)
        refine absurd hz (not_lt.mpr ?_)
        unfold rightDerivative
        apply Filter.le_liminf_of_le (by isBoundedDefault)
        filter_upwards [self_mem_nhdsWithin] with ε hε
        have hε' : (0:ℝ) < ε := hε
        have key : ((r - ε * (K - r) : ℝ) : EReal) ≤ p.h (ε • z) := by
          apply le_iInf; intro x
          unfold Program.primalAt
          by_cases hfx : p.f x = ⊤
          · rw [hfx]
            have : -p.g (p.A x - ε • z) ≠ ⊥ := by
              intro h; apply p.g_no_pos_inf (p.A x - ε • z)
              rw [← neg_neg (p.g _), h]; rfl
            rw [sub_eq_add_neg (⊤:EReal), EReal.top_add_of_ne_bot this]; exact le_top
          by_cases hgx : p.g (p.A x - ε • z) = ⊥
          · rw [hgx, EReal.sub_bot (p.f_no_neg_inf x)]; exact le_top
          obtain ⟨α, hα⟩ : ∃ a : ℝ, p.f x = a :=
            ⟨_, (EReal.coe_toReal hfx (p.f_no_neg_inf x)).symm⟩
          obtain ⟨β, hβ⟩ : ∃ b : ℝ, p.g (p.A x - ε • z) = b :=
            ⟨_, (EReal.coe_toReal (p.g_no_pos_inf _) hgx).symm⟩
          have hxC : x ∈ effDomF p := by
            show p.f x < ⊤; rw [hα]; exact EReal.coe_lt_top _
          have hyD : p.A x - ε • z ∈ effDomG p := by
            show ⊥ < p.g _; rw [hβ]; exact EReal.bot_lt_coe _
          have hεzL : ε • z ∈ L := by
            have := hmemL x hxC _ hyD; rwa [sub_sub_cancel] at this
          have hzL : z ∈ L := by
            have := L.smul_mem ε⁻¹ hεzL
            rwa [smul_smul, inv_mul_cancel₀ hε'.ne', one_smul] at this
          obtain ⟨x', α', β', hfx', hgx', hK⟩ := hUW z hzU hzL
          set a := 1 / (1 + ε) with ha_def
          set bb := ε / (1 + ε) with hbb_def
          have h1ε : (0:ℝ) < 1 + ε := by linarith
          have ha : 0 ≤ a := by positivity
          have hb : 0 ≤ bb := by positivity
          have hab : a + bb = 1 := by rw [ha_def, hbb_def]; field_simp
          have hf'' : p.f (a • x + bb • x') ≤ ((a*α + bb*α' : ℝ) : EReal) := by
            have := hfc (show (x, α) ∈ {q : E × ℝ | p.f q.1 ≤ q.2} from hα.le)
              (show (x', α') ∈ {q : E × ℝ | p.f q.1 ≤ q.2} from hfx') ha hb hab
            simpa using this
          have hg'' : -p.g (p.A (a • x + bb • x') - 0) ≤ ((a*(-β) + bb*β' : ℝ) : EReal) := by
            have := hgc (show (p.A x - ε • z, -β) ∈ {q : F × ℝ | -p.g q.1 ≤ q.2} by
                show -p.g _ ≤ _; rw [hβ]; rfl)
              (show (p.A x' + z, β') ∈ {q : F × ℝ | -p.g q.1 ≤ q.2} from hgx') ha hb hab
            have heq : a • (p.A x - ε • z) + bb • (p.A x' + z) = p.A (a • x + bb • x') - 0 := by
              rw [sub_zero, map_add, map_smul, map_smul, smul_sub, smul_add, smul_smul]
              have : a * ε = bb := by rw [ha_def, hbb_def]; field_simp
              rw [this]; abel
            simp only [Set.mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at this
            rwa [heq] at this
          have hle : (r:EReal) ≤ ((a*α + bb*α' : ℝ):EReal) + ((a*(-β) + bb*β' : ℝ):EReal) := by
            rw [← hr0]
            calc p.h 0 ≤ p.primalAt 0 (a • x + bb • x') := iInf_le _ _
              _ = p.f (a • x + bb • x') + -p.g (p.A (a • x + bb • x') - 0) := sub_eq_add_neg _ _
              _ ≤ _ := add_le_add hf'' hg''
          rw [← EReal.coe_add, EReal.coe_le_coe_iff] at hle
          rw [hα, hβ, ← EReal.coe_sub, EReal.coe_le_coe_iff]
          have h1 : (1 + ε) * (a*α + bb*α' + (a*(-β) + bb*β')) = α - β + ε * (α' + β') := by
            rw [ha_def, hbb_def]; field_simp; ring
          have h2 := mul_le_mul_of_nonneg_left hle h1ε.le
          have h3 := mul_le_mul_of_nonneg_left hK hε'.le
          nlinarith
        generalize p.h (ε • z) = H at key ⊢
        induction H using EReal.rec with
        | bot => exact absurd key (not_le.mpr (EReal.bot_lt_coe _))
        | coe c =>
            rw [EReal.coe_le_coe_iff] at key
            rw [← EReal.coe_sub, ← EReal.coe_mul, EReal.coe_le_coe_iff]
            have : -(K - r) = ε⁻¹ * (-(ε * (K - r))) := by field_simp
            rw [this]
            exact mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hε'.le)
        | top =>
            rw [EReal.top_sub_coe, EReal.coe_mul_top_of_pos (inv_pos.mpr hε')]; exact le_top
