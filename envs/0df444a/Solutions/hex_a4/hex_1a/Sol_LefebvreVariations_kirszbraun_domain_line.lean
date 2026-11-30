-- Prove2me | solution 1 for LefebvreVariations.kirszbraun_domain_line
-- status  : ACCEPTED   (prove)
-- author  : @patunz
-- created : 2026-11-30T11:42:42.822681+00:00
-- url     : https://prove2.me/submissions/880a44e0-d536-461d-9fcf-7669464d4ffd

import Mathlib

set_option autoImplicit false

open Set Filter Topology

namespace KzAux

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### Extension from a closed subset of the line -/

open Classical in
/-- Value at `t` of the interpolation between the nearest points of `L` (below) and `R`
(above). -/
noncomputable def H (h : ℝ → E) (L R : Set ℝ) (t : ℝ) : E :=
  if L.Nonempty then
    (if R.Nonempty then
      h (sSup L) + ((t - sSup L) / (sInf R - sSup L)) • (h (sInf R) - h (sSup L))
    else h (sSup L))
  else (if R.Nonempty then h (sInf R) else 0)

/-- The extension. -/
noncomputable def G (C : Set ℝ) (h : ℝ → E) (t : ℝ) : E := H h (C ∩ Iic t) (C ∩ Ici t) t

theorem left_facts {C : Set ℝ} (hC : IsClosed C) (t : ℝ) (hne : (C ∩ Iic t).Nonempty) :
    sSup (C ∩ Iic t) ∈ C ∧ sSup (C ∩ Iic t) ≤ t ∧ ∀ c ∈ C, c ≤ t → c ≤ sSup (C ∩ Iic t) := by
  have hb : BddAbove (C ∩ Iic t) := ⟨t, fun x hx => hx.2⟩
  have hm := (hC.inter isClosed_Iic).csSup_mem hne hb
  exact ⟨hm.1, hm.2, fun c hc hct => le_csSup hb ⟨hc, hct⟩⟩

theorem right_facts {C : Set ℝ} (hC : IsClosed C) (t : ℝ) (hne : (C ∩ Ici t).Nonempty) :
    sInf (C ∩ Ici t) ∈ C ∧ t ≤ sInf (C ∩ Ici t) ∧ ∀ c ∈ C, t ≤ c → sInf (C ∩ Ici t) ≤ c := by
  have hb : BddBelow (C ∩ Ici t) := ⟨t, fun x hx => hx.2⟩
  have hm := (hC.inter isClosed_Ici).csInf_mem hne hb
  exact ⟨hm.1, hm.2, fun c hc hct => csInf_le hb ⟨hc, hct⟩⟩

/-- Distance from the extension to the values on `C`. -/
theorem F1 {C : Set ℝ} (hC : IsClosed C) (h : ℝ → E) (K : ℝ) (hK : 0 ≤ K)
    (hLip : ∀ x ∈ C, ∀ y ∈ C, ‖h x - h y‖ ≤ K * |x - y|) (t : ℝ) (c : ℝ) (hc : c ∈ C) :
    ‖G C h t - h c‖ ≤ K * |t - c| := by
  unfold G H
  by_cases hL : (C ∩ Iic t).Nonempty
  · obtain ⟨haC, hat, hamax⟩ := left_facts hC t hL
    by_cases hR : (C ∩ Ici t).Nonempty
    · obtain ⟨hbC, htb, hbmin⟩ := right_facts hC t hR
      rw [if_pos hL, if_pos hR]
      set a := sSup (C ∩ Iic t) with ha
      set b := sInf (C ∩ Ici t) with hb
      rcases eq_or_lt_of_le (hat.trans htb) with hab | hab
      · -- `a = b = t`
        have hta : t = a := le_antisymm (hab ▸ htb) hat
        have hba0 : b - a = 0 := by rw [← hab, sub_self]
        rw [hba0, div_zero, zero_smul, add_zero, hta]
        exact hLip a haC c hc
      · have hd : 0 < b - a := sub_pos.2 hab
        have hlam0 : 0 ≤ (t - a) / (b - a) := div_nonneg (sub_nonneg.2 hat) hd.le
        have hlam : (t - a) / (b - a) * (b - a) = t - a := div_mul_cancel₀ _ hd.ne'
        have hba : ‖h b - h a‖ ≤ K * (b - a) := by
          have := hLip b hbC a haC
          rwa [abs_of_pos hd] at this
        rcases le_total c t with hct | hct
        · have hca : c ≤ a := hamax c hc hct
          have e : h a + ((t - a) / (b - a)) • (h b - h a) - h c =
              (h a - h c) + ((t - a) / (b - a)) • (h b - h a) := by module
          have h1 : ‖h a - h c‖ ≤ K * (a - c) := by
            have := hLip a haC c hc
            rwa [abs_of_nonneg (sub_nonneg.2 hca)] at this
          have h2 : ‖((t - a) / (b - a)) • (h b - h a)‖ ≤ K * (t - a) := by
            rw [norm_smul, Real.norm_of_nonneg hlam0]
            calc (t - a) / (b - a) * ‖h b - h a‖ ≤ (t - a) / (b - a) * (K * (b - a)) :=
                  mul_le_mul_of_nonneg_left hba hlam0
              _ = K * ((t - a) / (b - a) * (b - a)) := by ring
              _ = K * (t - a) := by rw [hlam]
          rw [e, abs_of_nonneg (sub_nonneg.2 hct)]
          calc ‖(h a - h c) + ((t - a) / (b - a)) • (h b - h a)‖
              ≤ ‖h a - h c‖ + ‖((t - a) / (b - a)) • (h b - h a)‖ := norm_add_le _ _
            _ ≤ K * (a - c) + K * (t - a) := add_le_add h1 h2
            _ = K * (t - c) := by ring
        · have hbc : b ≤ c := hbmin c hc hct
          have hlam1 : 0 ≤ 1 - (t - a) / (b - a) := by
            rw [sub_nonneg, div_le_one hd]
            linarith
          have e : h a + ((t - a) / (b - a)) • (h b - h a) - h c =
              (h b - h c) + (1 - (t - a) / (b - a)) • (h a - h b) := by module
          have h1 : ‖h b - h c‖ ≤ K * (c - b) := by
            have := hLip b hbC c hc
            rwa [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hbc)] at this
          have hab' : ‖h a - h b‖ ≤ K * (b - a) := by
            rw [norm_sub_rev]
            exact hba
          have h2 : ‖(1 - (t - a) / (b - a)) • (h a - h b)‖ ≤ K * (b - t) := by
            rw [norm_smul, Real.norm_of_nonneg hlam1]
            calc (1 - (t - a) / (b - a)) * ‖h a - h b‖
                ≤ (1 - (t - a) / (b - a)) * (K * (b - a)) :=
                  mul_le_mul_of_nonneg_left hab' hlam1
              _ = K * ((b - a) - (t - a) / (b - a) * (b - a)) := by ring
              _ = K * (b - t) := by rw [hlam]; ring
          rw [e, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hct)]
          calc ‖(h b - h c) + (1 - (t - a) / (b - a)) • (h a - h b)‖
              ≤ ‖h b - h c‖ + ‖(1 - (t - a) / (b - a)) • (h a - h b)‖ := norm_add_le _ _
            _ ≤ K * (c - b) + K * (b - t) := add_le_add h1 h2
            _ = K * (c - t) := by ring
    · rw [if_pos hL, if_neg hR]
      have hct : c ≤ t := by
        by_contra hcon
        exact hR ⟨c, hc, (not_le.1 hcon).le⟩
      have hca := hamax c hc hct
      have h1 := hLip _ haC c hc
      rw [abs_of_nonneg (sub_nonneg.2 hca)] at h1
      rw [abs_of_nonneg (sub_nonneg.2 hct)]
      exact h1.trans (mul_le_mul_of_nonneg_left (by linarith) hK)
  · have htc : t ≤ c := by
      by_contra hcon
      exact hL ⟨c, hc, (not_le.1 hcon).le⟩
    have hR : (C ∩ Ici t).Nonempty := ⟨c, hc, htc⟩
    obtain ⟨hbC, htb, hbmin⟩ := right_facts hC t hR
    rw [if_neg hL, if_pos hR]
    have hbc := hbmin c hc htc
    have h1 := hLip _ hbC c hc
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hbc)] at h1
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 htc)]
    exact h1.trans (mul_le_mul_of_nonneg_left (by linarith) hK)

/-- Inside a gap of `C` the extension is affine or constant. -/
theorem F2 {C : Set ℝ} (hC : IsClosed C) (h : ℝ → E) (K : ℝ) (hK : 0 ≤ K)
    (hLip : ∀ x ∈ C, ∀ y ∈ C, ‖h x - h y‖ ≤ K * |x - y|) (t u : ℝ) (htu : t < u)
    (hno : ∀ c ∈ C, ¬ (t ≤ c ∧ c ≤ u)) : ‖G C h t - G C h u‖ ≤ K * |t - u| := by
  have hLeq : C ∩ Iic u = C ∩ Iic t := by
    ext c
    constructor
    · rintro ⟨hc, hcu⟩
      refine ⟨hc, ?_⟩
      by_contra hcon
      exact hno c hc ⟨(not_le.1 hcon).le, hcu⟩
    · rintro ⟨hc, hct⟩
      exact ⟨hc, le_trans hct htu.le⟩
  have hReq : C ∩ Ici u = C ∩ Ici t := by
    ext c
    constructor
    · rintro ⟨hc, huc⟩
      exact ⟨hc, le_trans htu.le huc⟩
    · rintro ⟨hc, htc⟩
      refine ⟨hc, ?_⟩
      by_contra hcon
      exact hno c hc ⟨htc, (not_le.1 hcon).le⟩
  have hGu : G C h u = H h (C ∩ Iic t) (C ∩ Ici t) u := by
    unfold G
    rw [hLeq, hReq]
  have hnn : 0 ≤ K * |t - u| := mul_nonneg hK (abs_nonneg _)
  rw [hGu]
  unfold G H
  by_cases hL : (C ∩ Iic t).Nonempty
  · by_cases hR : (C ∩ Ici t).Nonempty
    · obtain ⟨haC, hat, -⟩ := left_facts hC t hL
      obtain ⟨hbC, htb, -⟩ := right_facts hC t hR
      rw [if_pos hL, if_pos hR, if_pos hL, if_pos hR]
      set a := sSup (C ∩ Iic t) with ha
      set b := sInf (C ∩ Ici t) with hb
      have hub : u < b := by
        by_contra hcon
        exact hno b hbC ⟨htb, not_lt.1 hcon⟩
      have hd : 0 < b - a := by linarith
      have hba : ‖h b - h a‖ ≤ K * (b - a) := by
        have := hLip b hbC a haC
        rwa [abs_of_pos hd] at this
      have e : h a + ((t - a) / (b - a)) • (h b - h a)
          - (h a + ((u - a) / (b - a)) • (h b - h a)) =
          ((t - u) / (b - a)) • (h b - h a) := by
        have : (t - a) / (b - a) - (u - a) / (b - a) = (t - u) / (b - a) := by
          rw [← sub_div]
          congr 1
          ring
        rw [← this]
        module
      rw [e, norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hd]
      calc |t - u| / (b - a) * ‖h b - h a‖ ≤ |t - u| / (b - a) * (K * (b - a)) :=
            mul_le_mul_of_nonneg_left hba (div_nonneg (abs_nonneg _) hd.le)
        _ = K * |t - u| := by
            field_simp
    · rw [if_pos hL, if_neg hR, if_pos hL, if_neg hR, sub_self, norm_zero]
      exact hnn
  · by_cases hR : (C ∩ Ici t).Nonempty
    · rw [if_neg hL, if_pos hR, if_neg hL, sub_self, norm_zero]
      exact hnn
    · rw [if_neg hL, if_neg hR, if_neg hL, sub_self, norm_zero]
      exact hnn

/-- Extension from a closed subset of the line, with the same constant. -/
theorem core {C : Set ℝ} (hC : IsClosed C) (h : ℝ → E) (K : ℝ) (hK : 0 ≤ K)
    (hLip : ∀ x ∈ C, ∀ y ∈ C, ‖h x - h y‖ ≤ K * |x - y|) :
    (∀ t u : ℝ, ‖G C h t - G C h u‖ ≤ K * |t - u|) ∧ ∀ x ∈ C, G C h x = h x := by
  have hmono : ∀ t u : ℝ, t ≤ u → ‖G C h t - G C h u‖ ≤ K * |t - u| := by
    intro t u htu
    rcases eq_or_lt_of_le htu with rfl | hlt
    · rw [sub_self, norm_zero, sub_self, abs_zero, mul_zero]
    · by_cases hex : ∃ c ∈ C, t ≤ c ∧ c ≤ u
      · obtain ⟨c, hc, htc, hcu⟩ := hex
        have h1 := F1 hC h K hK hLip t c hc
        have h2 := F1 hC h K hK hLip u c hc
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 htc)] at h1
        rw [abs_of_nonneg (sub_nonneg.2 hcu)] at h2
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 htu)]
        calc ‖G C h t - G C h u‖ = ‖(G C h t - h c) - (G C h u - h c)‖ := by
              congr 1
              abel
          _ ≤ ‖G C h t - h c‖ + ‖G C h u - h c‖ := norm_sub_le _ _
          _ ≤ K * (c - t) + K * (u - c) := add_le_add h1 h2
          _ = K * (u - t) := by ring
      · have hno : ∀ c ∈ C, ¬ (t ≤ c ∧ c ≤ u) := fun c hc hcon => hex ⟨c, hc, hcon⟩
        exact F2 hC h K hK hLip t u hlt hno
  constructor
  · intro t u
    rcases le_total t u with htu | hut
    · exact hmono t u htu
    · rw [norm_sub_rev, abs_sub_comm]
      exact hmono u t hut
  · intro x hx
    have := F1 hC h K hK hLip x x hx
    rw [sub_self, abs_zero, mul_zero] at this
    exact sub_eq_zero.1 (norm_le_zero_iff.1 this)

/-! ### Extension to the closure -/

omit [NormedSpace ℝ E] in
theorem ext_closure [CompleteSpace E] (S : Set ℝ) (g : ℝ → E) (K : NNReal)
    (hg : LipschitzOnWith K g S) :
    ∃ h : ℝ → E, (∀ x ∈ closure S, ∀ y ∈ closure S, dist (h x) (h y) ≤ K * dist x y) ∧
      EqOn h g S := by
  have hlim : ∀ x ∈ closure S, ∃ y, Tendsto g (𝓝[S] x) (𝓝 y) := by
    intro x hx
    have : (𝓝[S] x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hx
    have hc : Cauchy (map g (𝓝[S] x)) := by
      rw [Metric.cauchy_iff]
      refine ⟨inferInstance, fun ε hε => ?_⟩
      have hK1 : (0 : ℝ) < (K : ℝ) + 1 := by positivity
      set δ : ℝ := ε / (2 * ((K : ℝ) + 1)) with hδ
      have hδ0 : 0 < δ := by positivity
      refine ⟨g '' (S ∩ Metric.ball x δ),
        image_mem_map (inter_mem_nhdsWithin S (Metric.ball_mem_nhds x hδ0)), ?_⟩
      rintro _ ⟨p, ⟨hpS, hp⟩, rfl⟩ _ ⟨q, ⟨hqS, hq⟩, rfl⟩
      have h1 := hg.dist_le_mul p hpS q hqS
      have h2 : dist p q < 2 * δ := by
        have := dist_triangle_right p q x
        rw [Metric.mem_ball] at hp hq
        linarith
      have h3 : (K : ℝ) * dist p q ≤ (K : ℝ) * (2 * δ) :=
        mul_le_mul_of_nonneg_left h2.le K.coe_nonneg
      have h4 : (K : ℝ) * (2 * δ) < ε := by
        have : ((K : ℝ) + 1) * (2 * δ) = ε := by
          rw [hδ]
          field_simp
        nlinarith
      linarith
    obtain ⟨y, hy⟩ := CompleteSpace.complete hc
    exact ⟨y, hy⟩
  refine ⟨extendFrom S g, ?_, ?_⟩
  · intro x hx y hy
    obtain ⟨vx, hvx⟩ := hlim x hx
    obtain ⟨vy, hvy⟩ := hlim y hy
    rw [extendFrom_eq hx hvx, extendFrom_eq hy hvy]
    have : (𝓝[S] x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hx
    have : (𝓝[S] y).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hy
    have t1 : Tendsto (fun p : ℝ × ℝ => dist (g p.1) (g p.2)) (𝓝[S] x ×ˢ 𝓝[S] y)
        (𝓝 (dist vx vy)) :=
      (hvx.comp tendsto_fst).dist (hvy.comp tendsto_snd)
    have t2 : Tendsto (fun p : ℝ × ℝ => (K : ℝ) * dist p.1 p.2) (𝓝[S] x ×ˢ 𝓝[S] y)
        (𝓝 ((K : ℝ) * dist x y)) := by
      have hx' : Tendsto (fun p : ℝ × ℝ => p.1) (𝓝[S] x ×ˢ 𝓝[S] y) (𝓝 x) :=
        tendsto_fst.mono_right nhdsWithin_le_nhds
      have hy' : Tendsto (fun p : ℝ × ℝ => p.2) (𝓝[S] x ×ˢ 𝓝[S] y) (𝓝 y) :=
        tendsto_snd.mono_right nhdsWithin_le_nhds
      exact (hx'.dist hy').const_mul _
    refine le_of_tendsto_of_tendsto t1 t2 ?_
    filter_upwards [prod_mem_prod (self_mem_nhdsWithin (a := x) (s := S))
      (self_mem_nhdsWithin (a := y) (s := S))] with p hp
    exact hg.dist_le_mul p.1 hp.1 p.2 hp.2
  · intro x hx
    exact extendFrom_eq (subset_closure hx) (hg.continuousOn x hx)

/-! ### The line as `EuclideanSpace ℝ (Fin 1)` -/

theorem dist_fin_one (x y : EuclideanSpace ℝ (Fin 1)) : dist x y = |x 0 - y 0| := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_one, Real.sqrt_sq dist_nonneg, Real.dist_eq]

/-- The point of the line with coordinate `t`. -/
noncomputable def ψ (t : ℝ) : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 => t)

theorem ψ_apply (t : ℝ) : ψ t 0 = t := rfl

theorem ψ_coord (x : EuclideanSpace ℝ (Fin 1)) : ψ (x 0) = x := by
  ext i
  have : i = 0 := Subsingleton.elim _ _
  rw [this]
  rfl

end KzAux

open KzAux in
theorem solution {ι' : Type} [Fintype ι'] (A : Set (EuclideanSpace ℝ (Fin 1)))
    (f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ ι') (K : NNReal) (hf : LipschitzOnWith K f A) :
    ∃ F : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ ι', LipschitzWith K F ∧ Set.EqOn F f A := by
  -- transport to the real line
  have hg : LipschitzOnWith K (fun t : ℝ => f (ψ t)) {t : ℝ | ψ t ∈ A} := by
    refine LipschitzOnWith.of_dist_le_mul fun t ht s hs => ?_
    have := hf.dist_le_mul (ψ t) ht (ψ s) hs
    rwa [dist_fin_one, ψ_apply, ψ_apply, ← Real.dist_eq] at this
  obtain ⟨h, hh, heq⟩ := ext_closure {t : ℝ | ψ t ∈ A} (fun t : ℝ => f (ψ t)) K hg
  have hLip : ∀ x ∈ closure {t : ℝ | ψ t ∈ A}, ∀ y ∈ closure {t : ℝ | ψ t ∈ A},
      ‖h x - h y‖ ≤ (K : ℝ) * |x - y| := by
    intro x hx y hy
    have := hh x hx y hy
    rwa [dist_eq_norm, Real.dist_eq] at this
  obtain ⟨hG, hGeq⟩ := core isClosed_closure h (K : ℝ) K.coe_nonneg hLip
  refine ⟨fun x => G (closure {t : ℝ | ψ t ∈ A}) h (x 0), ?_, ?_⟩
  · refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [dist_eq_norm, dist_fin_one]
    exact hG (x 0) (y 0)
  · intro x hx
    have hmem : x 0 ∈ {t : ℝ | ψ t ∈ A} := by
      show ψ (x 0) ∈ A
      rw [ψ_coord]
      exact hx
    show G (closure {t : ℝ | ψ t ∈ A}) h (x 0) = f x
    rw [hGeq (x 0) (subset_closure hmem), heq hmem]
    show f (ψ (x 0)) = f x
    rw [ψ_coord]


