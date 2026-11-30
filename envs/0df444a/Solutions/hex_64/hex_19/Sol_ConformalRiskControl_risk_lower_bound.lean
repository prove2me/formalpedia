-- Prove2me | solution 1 for ConformalRiskControl.risk_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T19:13:49.656825+00:00
-- url     : https://prove2.me/submissions/8a50522c-9797-4db0-b33d-7abf588e2938

import Mathlib
import Definitions.hex_ee.hex_1b.Def_ConformalRiskControl_Basic

open MeasureTheory ProbabilityTheory Filter

namespace ConformalRiskControl

theorem _root_.solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (n : ℕ) (hn : 0 < n) (a b : ℝ) (hab : a < b) (B α : ℝ)
    (hαB : α < B) (L : Fin (n + 1) → Ω → ℝ → ℝ) (hiid : IsIID P (Set.Icc a b) L)
    (hanti : ∀ i ω, AntitoneOn (L i ω) (Set.Icc a b))
    (hrc : ∀ i ω, IsRightContOn (Set.Icc a b) (L i ω))
    (h5 : ∀ᵐ ω ∂P, ∀ i, LossBounds (Set.Icc a b) B α (L i ω))
    (hnonneg : ∀ᵐ ω ∂P, ∀ i, ∀ x ∈ Set.Icc a b, 0 ≤ L i ω x)
    (hjump : ∀ i, ∀ x ∈ Set.Ioc a b, P {ω | 0 < jump (L i ω) x} = 0)
    (hend : ∀ᵐ ω ∂P, ∀ i, α ≤ L i ω a) :
    ((α - 2 * B / (n + 1) : ℝ) : EReal) ≤
      upperExp P B (fun ω =>
        L (Fin.last n) ω (lhat (Set.Icc a b) B α (fun i : Fin n => L i.castSucc ω))) := by
  classical
  have hbudget (ω : Ω) (hω : ∀ i, LossBounds (Set.Icc a b) B α (L i ω))
      (h0 : ∀ i, ∀ x ∈ Set.Icc a b, 0 ≤ L i ω x) (x : ℝ) (hx : x ∈ Set.Icc a b) :
      (n:ℝ)/(n+1)*empRisk (fun i : Fin n => L i.castSucc ω) x + B/(n+1)
        ≤ empRisk (fun i => L i ω) x + B/(n+1) := by
    have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    have H := h0 (Fin.last n) x hx
    unfold empRisk
    rw [Fin.sum_univ_castSucc (fun i => L i ω x)]
    push_cast
    field_simp [hn']
    nlinarith
  let Λ := Set.Icc a b
  have hΛ : IsCompact Λ := isCompact_Icc
  have hΛne : Λ.Nonempty := ⟨a, le_rfl, hab.le⟩
  have hbtop : sSup Λ = b := csSup_Icc hab.le
  have hB : 0 ≤ B := by
    obtain ⟨ω,hω,hω'⟩ := (h5.and hnonneg).exists
    exact (hω' (Fin.last n) a ⟨le_rfl,hab.le⟩).trans ((hω _).1 _ ⟨le_rfl,hab.le⟩)
  let τ := α - B / (n+1)
  let γ := α - 2*B / (n+1)
  have hγ : γ ≤ α := sub_le_self _ (by positivity : 0 ≤ 2*B / ((n:ℝ)+1))
  have jumpBound
    (m : ℕ) (hm : 0 < m) (a b : ℝ) (hab : a < b) (B : ℝ) (L : Fin m → Ω → ℝ → ℝ)
    (hiid : IsIID P (Set.Icc a b) L) (hanti : ∀ i ω, AntitoneOn (L i ω) (Set.Icc a b))
    (hrc : ∀ i ω, IsRightContOn (Set.Icc a b) (L i ω))
    (hbd : ∀ᵐ ω ∂P, ∀ i, ∀ x ∈ Set.Icc a b, 0 ≤ L i ω x ∧ L i ω x ≤ B)
    (hjump : ∀ i, ∀ x ∈ Set.Ioc a b, P {ω | 0 < jump (L i ω) x} = 0) :
    ∀ᵐ ω ∂P, ∀ x ∈ Set.Ioc a b, jump (empRisk fun i => L i ω) x ≤ B / m := by
    classical
    have randomCross (i : Fin m) (r : ℚ) (t : ℝ) (ht : t ∈ Set.Ioc a b) :
        P {ω | L i ω t < r ∧ (r:ℝ) < Function.leftLim (L i ω) t} = 0 := by
      apply measure_mono_null _ (hjump i t ht)
      intro ω h
      change 0 < Function.leftLim (L i ω) t - L i ω t
      exact sub_pos.mpr (h.1.trans h.2)
    have rationalWitness (i : Fin m) (ω : Ω) (t : ℝ) (h : 0 < jump (L i ω) t) :
        ∃ r : ℚ, L i ω t < r ∧ (r:ℝ) < Function.leftLim (L i ω) t :=
      exists_rat_btwn (sub_pos.mp h)
    have jumpAverage (ω : Ω) (hb : ∀ i, ∀ x ∈ Set.Icc a b, 0 ≤ L i ω x ∧ L i ω x ≤ B)
        (x : ℝ) (hx : x ∈ Set.Ioc a b) :
        jump (empRisk fun i => L i ω) x = (∑ i, jump (L i ω) x) / m := by
      have ht (i : Fin m) : Tendsto (L i ω) (nhdsWithin x (Set.Iio x)) (nhds (Function.leftLim (L i ω) x)) := by
        obtain ⟨g,hg,he⟩ := (hanti i ω).exists_antitone_extension
          (show BddBelow (L i ω '' Set.Icc a b) from ⟨0,by rintro _ ⟨t,ht,rfl⟩; exact (hb i t ht).1⟩)
          (show BddAbove (L i ω '' Set.Icc a b) from ⟨B,by rintro _ ⟨t,ht,rfl⟩; exact (hb i t ht).2⟩)
        have eq : g =ᶠ[nhdsWithin x (Set.Iio x)] L i ω := by
          filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds hx.1)] with t ht ht'
          exact (he ⟨ht'.le, (show t < x from ht).le.trans hx.2⟩).symm
        have H := (hg.tendsto_leftLim x).congr' eq
        rwa [leftLim_eq_of_tendsto H]
      have H := (tendsto_finsetSum Finset.univ fun i _ => ht i).div_const (m:ℝ)
      unfold jump empRisk
      rw [leftLim_eq_of_tendsto H, Finset.sum_sub_distrib, sub_div]
    have reduce (ω : Ω) (hb : ∀ i, ∀ x ∈ Set.Icc a b, 0 ≤ L i ω x ∧ L i ω x ≤ B)
        (x : ℝ) (hx : x ∈ Set.Ioc a b)
        (hdis : ∀ i j, 0 < jump (L i ω) x → 0 < jump (L j ω) x → i = j) :
        jump (empRisk fun i => L i ω) x ≤ B / m := by
      rw [jumpAverage ω hb x hx]
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg m)
      have hx' : x ∈ Set.Icc a b := ⟨hx.1.le,hx.2⟩
      have hB := (hb ⟨0,hm⟩ x hx').1.trans (hb ⟨0,hm⟩ x hx').2
      by_cases H : ∃ i, 0 < jump (L i ω) x
      · obtain ⟨i,hi⟩ := H
        have he : ∀ᶠ t in nhdsWithin x (Set.Iio x), L i ω t ≤ B := by
          filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds hx.1)] with t ht ha
          exact (hb i t ⟨ha.le,(show t < x from ht).le.trans hx.2⟩).2
        have hleft : Function.leftLim (L i ω) x ≤ B := by
          by_cases H : ∃ y, Tendsto (L i ω) (nhdsWithin x (Set.Iio x)) (nhds y)
          · exact le_of_tendsto (tendsto_leftLim_of_tendsto H) he
          · rw [leftLim_eq_of_not_tendsto _ H]
            exact (hb i x hx').2
        calc
          _ ≤ ∑ j : Fin m, (if j = i then B else 0) := by
            apply Finset.sum_le_sum
            intro j _
            split_ifs with e
            · subst j; unfold jump; linarith [(hb i x hx').1]
            · exact le_of_not_gt (fun hj => e (hdis _ _ hj hi))
          _ = B := by simp
      · push_neg at H
        exact (Finset.sum_nonpos fun i _ => H i).trans hB
    let Q := {q : ℚ // (q : ℝ) ∈ Set.Ioo a b}
    obtain ⟨q₀,hq₀,hq₁⟩ := exists_rat_btwn hab
    letI : Nonempty Q := ⟨⟨q₀,hq₀,hq₁⟩⟩
    let path (i : Fin m) (ω : Ω) (x : Set.Icc a b) := L i ω x
    let point (q : Q) : Set.Icc a b := ⟨(q.val : ℝ),q.property.1.le,q.property.2.le⟩
    let score (r : ℚ) (f : Set.Icc a b → ℝ) (q : Q) : ℝ :=
      if f (point q) < r then (point q).val else b
    let time (r : ℚ) (f : Set.Icc a b → ℝ) := ⨅ q : Q, score r f q
    have mt (r : ℚ) : Measurable (time r) := by
      apply Measurable.iInf
      intro q
      exact Measurable.ite (measurableSet_lt (measurable_pi_apply _) measurable_const)
        measurable_const measurable_const
    have mp (i : Fin m) : Measurable (path i) :=
      measurable_pi_lambda _ fun x => hiid.1 i x x.property
    have locate (i : Fin m) (ω : Ω) (x : ℝ) (hx : x ∈ Set.Ioc a b) (r : ℚ)
        (hr : L i ω x < r ∧ (r:ℝ) < Function.leftLim (L i ω) x) :
        time r (path i ω) = x := by
      have hb₁ : BddBelow (L i ω '' Set.Icc a b) := by
        refine ⟨L i ω b, ?_⟩
        rintro _ ⟨z,hz,rfl⟩
        exact hanti i ω hz ⟨hab.le,le_rfl⟩ hz.2
      have hb₂ : BddAbove (L i ω '' Set.Icc a b) := by
        refine ⟨L i ω a, ?_⟩
        rintro _ ⟨z,hz,rfl⟩
        exact hanti i ω ⟨le_rfl,hab.le⟩ hz hz.1
      obtain ⟨g,hg,he⟩ := (hanti i ω).exists_antitone_extension hb₁ hb₂
      have eq : g =ᶠ[nhdsWithin x (Set.Iio x)] L i ω := by
        filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds hx.1)] with z hz ha
        exact (he ⟨ha.le,(show z < x from hz).le.trans hx.2⟩).symm
      have hl := leftLim_eq_of_tendsto ((hg.tendsto_leftLim x).congr' eq)
      have lower (q : Q) : x ≤ score r (path i ω) q := by
        dsimp only [score]
        split_ifs with h
        · by_contra! hq
          have hh := hg.leftLim_le hq
          rw [← hl, ← he (point q).property] at hh
          exact (hr.2.trans_le hh).not_ge (le_of_lt h)
        · exact hx.2
      have bound := (show BddBelow (Set.range (score r (path i ω))) from
        ⟨x,Set.forall_mem_range.mpr lower⟩)
      apply le_antisymm _ (le_ciInf lower)
      by_contra! bad
      have tb : time r (path i ω) ≤ b := by
        refine (ciInf_le bound (⟨q₀,hq₀,hq₁⟩ : Q)).trans ?_
        simp only [score]
        split_ifs
        · exact hq₁.le
        · exact le_rfl
      obtain ⟨q,hxq,hqt⟩ := exists_rat_btwn bad
      let k : Q := ⟨q,hx.1.trans hxq,hqt.trans_le tb⟩
      have less : path i ω (point k) < r :=
        (hanti i ω ⟨hx.1.le,hx.2⟩ (point k).property hxq.le).trans_lt hr.1
      have hk := ciInf_le bound k
      rw [show score r (path i ω) k = (q:ℝ) by simp [score,less,point,k]] at hk
      exact hqt.not_ge hk
    have pair (i j : Fin m) (r s : ℚ) : ∀ᵐ ω ∂P, ∀ x ∈ Set.Ioc a b, i ≠ j →
        time r (path i ω) = x → time s (path j ω) = x → ¬ 0 < jump (L i ω) x := by
      by_cases hij : i = j
      · exact Eventually.of_forall fun _ _ _ hn => (hn hij).elim
      let X := time r ∘ path i
      let Y := time s ∘ path j
      have hX : Measurable X := (mt r).comp (mp i)
      have hY : Measurable Y := (mt s).comp (mp j)
      have hind : IndepFun X Y P := (hiid.2.1.indepFun hij).comp (mt r) (mt s)
      let ν := P.map Y
      let A : Set ℝ := {x | 0 < ν {x}}
      have hc : A.Countable := by
        simpa [A] using (Measure.countable_meas_level_set_pos (μ := ν) (measurable_id : Measurable (id : ℝ → ℝ)))
      have hgood : ∀ᵐ ω ∂P, ∀ x ∈ A, x ∈ Set.Ioc a b → ¬ 0 < jump (L i ω) x := by
        apply (ae_ball_iff hc).2
        intro x _
        by_cases hx : x ∈ Set.Ioc a b
        · have h : ∀ᵐ ω ∂P, ¬ 0 < jump (L i ω) x := by
            simpa only [ae_iff,not_not] using hjump i x hx
          exact h.mono fun _ h _ => h
        · exact Eventually.of_forall fun _ h => (hx h).elim
      let good (z : ℝ × ℝ) := z.1 ≠ z.2 ∨ z.1 ∈ A
      have mg : MeasurableSet {z | good z} :=
        (measurableSet_eq_fun measurable_fst measurable_snd).compl.union
          (measurable_fst hc.measurableSet)
      have prod : ∀ᵐ z ∂(P.map X).prod ν, good z := by
        apply (Measure.ae_prod_iff_ae_ae mg).2
        apply Eventually.of_forall
        intro x
        by_cases hx : x ∈ A
        · exact Eventually.of_forall fun _ => Or.inr hx
        · have hz : ν {x} = 0 := nonpos_iff_eq_zero.mp (le_of_not_gt hx)
          have hn : ∀ᵐ y ∂ν, y ∉ ({x} : Set ℝ) := by
            simpa [ae_iff] using hz
          exact hn.mono fun y hy => Or.inl fun e => hy (Set.mem_singleton_iff.mpr e.symm)
      rw [← hind.map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable] at prod
      have diag := ae_of_ae_map (hX.prodMk hY).aemeasurable prod
      filter_upwards [diag,hgood] with ω hd hg
      intro x hx _ ex ey
      change X ω = x at ex
      change Y ω = x at ey
      change X ω ≠ Y ω ∨ X ω ∈ A at hd
      rw [ex,ey] at hd
      exact hg x (hd.resolve_left (fun h => h rfl)) hx
    have allPair : ∀ᵐ ω ∂P, ∀ i j r s, ∀ x ∈ Set.Ioc a b, i ≠ j →
        time r (path i ω) = x → time s (path j ω) = x → ¬ 0 < jump (L i ω) x := by
      simpa only [ae_all_iff] using pair
    filter_upwards [allPair,hbd] with ω h hb
    intro x hx
    apply reduce ω hb x hx
    intro i j hi hj
    by_contra hn
    obtain ⟨r,hr⟩ := rationalWitness i ω x hi
    obtain ⟨s,hs⟩ := rationalWitness j ω x hj
    exact h i j r s x hx hn (locate i ω x hx r hr) (locate j ω x hx s hs) hi
  have hbd : ∀ᵐ ω ∂P, ∀ i, ∀ x ∈ Λ, 0 ≤ L i ω x ∧ L i ω x ≤ B := by
    filter_upwards [hnonneg,h5] with ω h h' i x hx
    exact ⟨h i x hx,(h' i).1 x hx⟩
  have hj := jumpBound (n+1) (by omega) a b hab B L hiid hanti hrc hbd hjump
  have hexch : IsExchangeable P Λ L := by
    refine ⟨hiid.1, fun σ => ?_⟩
    let f (i : Fin (n+1)) (ω : Ω) (x : Λ) := L i ω x
    have hm (i) : AEMeasurable (f i) P := (measurable_pi_lambda _ fun (x : Λ) => hiid.1 i x.1 x.2).aemeasurable
    have hi : iIndepFun f P := hiid.2.1
    have hp := iIndepFun.precomp σ.injective hi
    change P.map (fun ω i => f (σ i) ω) = P.map (fun ω i => f i ω)
    rw [hp.map_fun_eq_pi_map (fun i => hm (σ i)), hi.map_fun_eq_pi_map hm]
    congr 1
    funext i
    exact (hiid.2.2 (σ i) i).map_eq
  have attain (f : ℝ → ℝ) (hr : IsRightContOn Λ f) (S : Set ℝ)
      (hS : S = {x ∈ Λ | f x ≤ τ}) (hne : S.Nonempty) : sInf S ∈ S := by
    have sub : S ⊆ Λ := fun x hx => (hS ▸ hx : x ∈ {x ∈ Λ | f x ≤ τ}).1
    have bd := hΛ.bddBelow.mono sub
    have hcl := csInf_mem_closure hne bd
    have hx := (closure_minimal sub hΛ.isClosed) hcl
    have hc := (hr _ hx).mono (show S ⊆ Λ ∩ Set.Ici (sInf S) from
      fun x h => ⟨sub h, csInf_le bd h⟩)
    nth_rw 1 [hS]
    exact ⟨hx, hc.closure_le hcl continuousWithinAt_const (fun x h => (hS ▸ h : x ∈ {x ∈ Λ | f x ≤ τ}).2)⟩
  let full (ω : Ω) := {x ∈ Λ | empRisk (fun i => L i ω) x ≤ τ ∨ x = b}
  let t (ω : Ω) := sInf (full ω)
  have subΛ (ω) : full ω ⊆ Λ := fun _ h => h.1
  have hne (ω) : (full ω).Nonempty := ⟨b,⟨hab.le,le_rfl⟩,Or.inr rfl⟩
  have ht (ω) : t ω ∈ Λ :=
    closure_minimal (subΛ ω) hΛ.isClosed (csInf_mem_closure (hne ω) (hΛ.bddBelow.mono (subΛ ω)))
  have hmin (ω) : t ω ∈ full ω := by
    by_cases e : t ω = b
    · exact ⟨ht ω,Or.inr e⟩
    let A := {x ∈ Λ | empRisk (fun i => L i ω) x ≤ τ}
    have sub : A ⊆ full ω := fun _ h => ⟨h.1,Or.inl h.2⟩
    have ha : A.Nonempty := by
      by_contra hh
      apply e
      apply le_antisymm (ht ω).2 (le_csInf (hne ω) ?_)
      intro x hx
      exact (hx.2.resolve_left (fun h => hh ⟨x,hx.1,h⟩)).ge
    have heq : t ω = sInf A := by
      apply le_antisymm (le_csInf ha fun x hx => csInf_le (hΛ.bddBelow.mono (subΛ ω)) (sub hx))
      apply le_csInf (hne ω)
      intro x hx
      obtain hh | rfl := hx.2
      · exact csInf_le (hΛ.bddBelow.mono (sub.trans (subΛ ω))) ⟨hx.1,hh⟩
      · obtain ⟨y,hy⟩ := ha
        exact (csInf_le (hΛ.bddBelow.mono (sub.trans (subΛ ω))) hy).trans hy.1.2
    have hrcF : IsRightContOn Λ (empRisk (fun i => L i ω)) := by
      intro x hx
      apply ContinuousWithinAt.div_const
      exact tendsto_finsetSum _ (fun i _ => (hrc i ω x hx).tendsto)
    rw [heq]
    exact sub (attain _ hrcF A rfl ha)
  have hdet (ω) (hb : ∀ i, LossBounds Λ B α (L i ω))
      (h0 : ∀ i, ∀ x ∈ Λ, 0 ≤ L i ω x) :
      L (Fin.last n) ω (t ω) ≤ L (Fin.last n) ω (lhat Λ B α (fun i : Fin n => L i.castSucc ω)) := by
    let S := {x ∈ Λ | (n:ℝ)/(n+1)*empRisk (fun i : Fin n => L i.castSucc ω) x + B/(n+1) ≤ α}
    change L _ _ _ ≤ L _ _ (infOrMax Λ S)
    unfold infOrMax
    split_ifs with hs
    · have sub : S ⊆ Λ := fun _ h => h.1
      have bd := hΛ.bddBelow.mono sub
      have hmem := closure_minimal sub hΛ.isClosed (csInf_mem_closure hs bd)
      apply hanti _ _ hmem (ht ω)
      rcases (hmin ω).2 with hh | e
      · apply csInf_le bd
        exact ⟨ht ω, (hbudget ω hb h0 _ (ht ω)).trans (by dsimp [τ] at hh; linarith)⟩
      · rw [e]; exact hmem.2
    · apply hanti _ _ (hΛ.sSup_mem hΛne) (ht ω)
      rcases (hmin ω).2 with hh | e
      · exact False.elim (hs ⟨t ω, ht ω, (hbudget ω hb h0 _ (ht ω)).trans
          (by dsimp [τ] at hh; linarith)⟩)
      · rw [hbtop, e]
  have hlow (ω) (hb : ∀ i, ∀ x ∈ Λ, 0 ≤ L i ω x ∧ L i ω x ≤ B)
      (he : ∀ i, α ≤ L i ω a)
      (hjω : ∀ x ∈ Set.Ioc a b, jump (empRisk fun i => L i ω) x ≤ B / (n+1:ℕ)) :
      γ ≤ empRisk (fun i => L i ω) (t ω) := by
    let R := empRisk (fun i => L i ω)
    have avg (x : ℝ) (c : ℝ) (h : ∀ i, c ≤ L i ω x) : c ≤ R x := by
      apply (le_div_iff₀ (by positivity : 0 < ((n+1:ℕ):ℝ))).2
      simpa [mul_comm] using Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)
    by_cases e : t ω = a
    · rw [e]; exact hγ.trans (avg a α he)
    have hx : t ω ∈ Set.Ioc a b := ⟨lt_of_le_of_ne (ht ω).1 (Ne.symm e),(ht ω).2⟩
    have anti : AntitoneOn R Λ := fun x hx y hy h => div_le_div_of_nonneg_right
      (Finset.sum_le_sum fun i _ => hanti i ω hx hy h) (by positivity)
    obtain ⟨g,hg,heq⟩ := anti.exists_antitone_extension
      (show BddBelow (R '' Λ) from ⟨0,by rintro _ ⟨x,hx,rfl⟩; exact avg x 0 fun i => (hb i x hx).1⟩)
      (show BddAbove (R '' Λ) from ⟨B,by
        rintro _ ⟨x,hx,rfl⟩
        apply (div_le_iff₀ (by positivity : 0 < ((n+1:ℕ):ℝ))).2
        simpa [mul_comm] using Finset.sum_le_sum (s := Finset.univ) (fun i _ => (hb i x hx).2)⟩)
    have ev : ∀ᶠ y in nhdsWithin (t ω) (Set.Iio (t ω)), y ∈ Λ ∧ y < t ω := by
      filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds hx.1)] with y hy hy'
      exact ⟨⟨hy'.le,(show y < t ω from hy).le.trans hx.2⟩,hy⟩
    have H := (hg.tendsto_leftLim (t ω)).congr' (ev.mono fun y hy => (heq hy.1).symm)
    have hleft : τ ≤ Function.leftLim R (t ω) := by
      rw [leftLim_eq_of_tendsto H]
      apply le_of_tendsto_of_tendsto tendsto_const_nhds H
      filter_upwards [ev] with y hy
      exact le_of_not_ge fun h => hy.2.not_ge (csInf_le (hΛ.bddBelow.mono (subΛ ω)) (show y ∈ full ω from ⟨hy.1,Or.inl h⟩))
    have hj' := hjω _ hx
    change Function.leftLim R (t ω) - R (t ω) ≤ _ at hj'
    push_cast at hj'
    change γ ≤ R (t ω)
    dsimp only [τ] at hleft
    dsimp only [γ]
    linarith [show 2*B / (n+1) = 2*(B/(n+1)) by ring]
  have htop : sSup Λ ∈ Λ := hΛ.sSup_mem hΛne
  let top : Λ := ⟨sSup Λ, htop⟩
  let d (q : ℚ) : Λ :=
    if hq : (Λ ∩ Set.Iic (q : ℝ)).Nonempty then
      ⟨sSup (Λ ∩ Set.Iic (q : ℝ)), ((hΛ.inter_right isClosed_Iic).sSup_mem hq).1⟩
    else
      top
  have hd_sandwich {x : ℝ} (hx : x ∈ Λ) {q : ℚ} (hxq : x ≤ (q : ℝ)) :
      x ≤ (d q : ℝ) ∧ (d q : ℝ) ≤ (q : ℝ) := by
    have hne_q : (Λ ∩ Set.Iic (q : ℝ)).Nonempty := ⟨x, hx, hxq⟩
    have hcomp_q : IsCompact (Λ ∩ Set.Iic (q : ℝ)) := hΛ.inter_right isClosed_Iic
    have hd_eq : (d q : ℝ) = sSup (Λ ∩ Set.Iic (q : ℝ)) := by dsimp [d]; rw [dif_pos hne_q]
    rw [hd_eq]
    exact ⟨le_csSup hcomp_q.bddAbove ⟨hx, hxq⟩, (hcomp_q.sSup_mem hne_q).2⟩
  let Φ (i : Fin (n + 1)) (z : Fin (n + 1) → Λ → ℝ) : ENNReal :=
    ⨅ q : ℚ,
      if (∑ j : Fin (n + 1), z j (d q)) / ((n + 1 : ℕ) : ℝ) ≤ τ then
        ENNReal.ofReal (B - z i (d q))
      else
        ENNReal.ofReal (B - z i top)
  have hmeas_eval (j : Fin (n + 1)) (x : Λ) :
      Measurable fun z : Fin (n + 1) → Λ → ℝ => z j x :=
    (measurable_pi_apply x).comp (measurable_pi_apply j)
  have hmeas_Φ (i : Fin (n + 1)) : Measurable (Φ i) := by
    refine Measurable.iInf fun q => Measurable.ite ?_ ?_ ?_
    · exact measurableSet_le
        ((Finset.univ.measurable_sum fun j _ => hmeas_eval j (d q)).div_const _)
        measurable_const
    · exact (measurable_const.sub (hmeas_eval i (d q))).ennreal_ofReal
    · exact (measurable_const.sub (hmeas_eval i top)).ennreal_ofReal
  let Z_map (ω : Ω) : Fin (n + 1) → Λ → ℝ := fun j (x : Λ) => L j ω x
  have hmeas_Z : Measurable Z_map :=
    measurable_pi_lambda _ fun j => measurable_pi_lambda _ fun x => hexch.1 j x.1 x.2
  have hmeas_Z_perm (σ : Equiv.Perm (Fin (n + 1))) :
      Measurable (fun ω j (x : Λ) => L (σ j) ω x) :=
    measurable_pi_lambda _ fun j => measurable_pi_lambda _ fun x => hexch.1 (σ j) x.1 x.2
  have hΦ_eq (ω : Ω) (hb : ∀ j, LossBounds Λ B α (L j ω)) (i : Fin (n + 1)) :
      Φ i (Z_map ω) = ENNReal.ofReal (B - L i ω (t ω)) := by
    have hm := hmin ω
    refine le_antisymm ?_ ?_
    · by_cases e : t ω = b
      · obtain ⟨q,hq,_⟩ := exists_rat_btwn (show b < b+1 by linarith)
        have hd := hd_sandwich (show b ∈ Λ from ⟨hab.le,le_rfl⟩) hq.le
        have ed : (d q : ℝ) = b := le_antisymm (d q).2.2 hd.1
        unfold Φ
        refine (iInf_le _ q).trans ?_
        split_ifs <;> simp [Z_map,ed,top,hbtop,e]
      refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
      have hε' : (0 : ℝ) < (ε : ℝ) := by exact_mod_cast hε
      let x := t ω
      obtain ⟨δ,hδ,H⟩ := Metric.continuousWithinAt_iff.1 (hrc i ω x hm.1) _ hε'
      obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (show x < x+δ by linarith)
      have hd := hd_sandwich hm.1 hq.le
      have hdist : dist (d q : ℝ) x < δ := by rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hd.1)]; linarith [hd.2]
      have hv := H ⟨(d q).2,hd.1⟩ hdist
      rw [Real.dist_eq, abs_lt] at hv
      have hf : (∑ j, Z_map ω j (d q)) / ((n+1:ℕ):ℝ) ≤ τ :=
        (div_le_div_of_nonneg_right (Finset.sum_le_sum fun j _ => hanti j ω hm.1 (d q).2 hd.1) (by positivity)).trans (hm.2.resolve_right e)
      unfold Φ
      refine (iInf_le _ q).trans ?_
      rw [if_pos hf]
      calc
        _ ≤ ENNReal.ofReal ((B - L i ω x) + (ε:ℝ)) := ENNReal.ofReal_le_ofReal (by change B - L i ω (d q) ≤ _; linarith [hv.1])
        _ ≤ _ := by simpa [x] using ENNReal.ofReal_add_le (p := B-L i ω x) (q := (ε:ℝ))
    · apply le_iInf
      intro q
      split_ifs with hf
      · apply ENNReal.ofReal_le_ofReal
        exact sub_le_sub_left (hanti i ω hm.1 (d q).2 (csInf_le (hΛ.bddBelow.mono (fun _ h => h.1 : full ω ⊆ Λ)) ⟨(d q).2,Or.inl hf⟩)) B
      · exact ENNReal.ofReal_le_ofReal (sub_le_sub_left (hanti i ω hm.1 htop (le_csSup hΛ.bddAbove hm.1)) B)
  let D (i : Fin (n+1)) := ∫⁻ ω, Φ i (Z_map ω) ∂P
  have heq (i : Fin (n+1)) : D i = D (Fin.last n) := by
    let σ := Equiv.swap (Fin.last n) i
    have hs (ω : Ω) : Φ (Fin.last n) (fun j x => L (σ j) ω x) = Φ i (Z_map ω) := by
      unfold Φ
      congr 1
      funext q
      simp only [Z_map, σ, Equiv.swap_apply_left]
      rw [Equiv.sum_comp (Equiv.swap (Fin.last n) i) (fun j => L j ω (d q))]
    unfold D
    simp_rw [← hs]
    rw [← lintegral_map (hmeas_Φ _) (hmeas_Z_perm σ), hexch.2 σ, lintegral_map (hmeas_Φ _) hmeas_Z]
  let k : ENNReal := (n+1:ℕ)
  let c := ENNReal.ofReal (B-γ)
  have hsum : ∀ᵐ ω ∂P, ∑ i, Φ i (Z_map ω) ≤ k*c := by
    filter_upwards [h5,hbd,hend,hj] with ω hb hb' he hjω
    simp_rw [hΦ_eq ω hb]
    have H := (le_div_iff₀ (by positivity : 0 < ((n+1:ℕ):ℝ))).1 (hlow ω hb' he hjω)
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => sub_nonneg.2 ((hb i).1 _ (ht ω)))]
    have R : ∑ i, (B - L i ω (t ω)) ≤ ((n+1:ℕ):ℝ)*(B-γ) := by
      rw [Finset.sum_sub_distrib]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      linarith
    simpa only [k,c, ENNReal.ofReal_natCast, ENNReal.ofReal_mul (by positivity : 0 ≤ ((n+1:ℕ):ℝ))] using ENNReal.ofReal_le_ofReal R
  have H := lintegral_mono_ae hsum
  rw [lintegral_const, measure_univ, mul_one, lintegral_finsetSum Finset.univ (f := fun i ω => Φ i (Z_map ω)) (fun i _ => (hmeas_Φ i).comp hmeas_Z)] at H
  change ∑ i, D i ≤ k*c at H
  have H' : D (Fin.last n) ≤ c := by
    apply (ENNReal.mul_le_mul_iff_right (a := k) (by simp [k]) (by simp [k])).1
    simpa only [heq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, k] using H
  let X (ω : Ω) := L (Fin.last n) ω (lhat Λ B α (fun i : Fin n => L i.castSucc ω))
  have HH : (∫⁻ ω, ENNReal.ofReal (B-X ω) ∂P) ≤ c := by
    refine (lintegral_mono_ae ?_).trans H'
    filter_upwards [h5,hnonneg] with ω hb h0
    change ENNReal.ofReal _ ≤ Φ _ (Z_map ω)
    rw [hΦ_eq ω hb]
    exact ENNReal.ofReal_le_ofReal (sub_le_sub_left (hdet ω hb h0) B)
  have HH' := EReal.coe_ennreal_le_coe_ennreal_iff.2 HH
  dsimp only [c] at HH'
  rw [EReal.coe_ennreal_ofReal, max_eq_left (by exact_mod_cast sub_nonneg.mpr (hγ.trans hαB.le))] at HH'
  unfold upperExp
  calc
    _ = (B:EReal) - ((B-γ:ℝ):EReal) := by simp [← EReal.coe_sub,γ,Nat.cast_add]
    _ ≤ _ := EReal.sub_le_sub le_rfl HH'

end ConformalRiskControl
