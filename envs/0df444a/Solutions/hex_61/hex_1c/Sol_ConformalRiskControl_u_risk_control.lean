-- Prove2me | solution 1 for ConformalRiskControl.u_risk_control
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T19:15:40.803165+00:00
-- url     : https://prove2.me/submissions/2d9e80f2-5741-4a4b-bc22-df9fc4c5f4e4

import Mathlib
import Definitions.hex_ee.hex_1b.Def_ConformalRiskControl_Basic

open MeasureTheory ProbabilityTheory Filter

namespace ConformalRiskControl

theorem _root_.solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (n k : ℕ) (hk : 1 < k) (hkn : k ≤ n) (Λ : Set ℝ)
    (hΛ : IsCompact Λ) (hΛne : Λ.Nonempty) (B α : ℝ) (hαB : α < B)
    (L : Finset (Fin (n + k)) → Ω → ℝ → ℝ) (hexch : IsExchangeableU P Λ n k L)
    (hanti : ∀ S : Finset (Fin (n + k)), S.card = k → ∀ ω, AntitoneOn (L S ω) Λ)
    (hrc : ∀ S : Finset (Fin (n + k)), S.card = k → ∀ ω, IsRightContOn Λ (L S ω))
    (h5 : ∀ᵐ ω ∂P, ∀ S : Finset (Fin (n + k)), S.card = k → LossBounds Λ B α (L S ω)) :
    upperExp P B (fun ω => L (testSubset n k) ω (lhatU Λ B α n k (fun S => L S ω)))
      ≤ (α : EReal) := by
  classical
  have attain (f : ℝ → ℝ) (hr : IsRightContOn Λ f) (S : Set ℝ)
      (hS : S = {x ∈ Λ | f x ≤ α}) (hne : S.Nonempty) : sInf S ∈ S := by
    have sub : S ⊆ Λ := fun x hx => (hS ▸ hx : x ∈ {x ∈ Λ | f x ≤ α}).1
    have bd := hΛ.bddBelow.mono sub
    have hcl := csInf_mem_closure hne bd
    have hx := (closure_minimal sub hΛ.isClosed) hcl
    have hc := (hr _ hx).mono (show S ⊆ Λ ∩ Set.Ici (sInf S) from
      fun x h => ⟨sub h, csInf_le bd h⟩)
    nth_rw 1 [hS]
    exact ⟨hx, hc.closure_le hcl continuousWithinAt_const (fun x h => (hS ▸ h : x ∈ {x ∈ Λ | f x ≤ α}).2)⟩
  have hcard : (testSubset n k).card = k := by
    let e : Fin k ↪ Fin (n+k) := ⟨fun i => ⟨n+i.val,by omega⟩,by intro i j h; apply Fin.ext; simpa using congrArg Fin.val h⟩
    have he : testSubset n k = Finset.univ.map e := by
      ext i
      simp only [testSubset, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      constructor
      · intro hi
        exact ⟨⟨i.val-n,by have := i.isLt; omega⟩,Fin.ext (by change n + (i.val - n) = i.val; omega)⟩
      · rintro ⟨j,rfl⟩
        change n ≤ n + j.val
        omega
    simp [he]
  let I := {s : Finset (Fin (n+k)) // s.card = k}
  let t : I := ⟨testSubset n k, hcard⟩
  let M := Fintype.card I
  have hM : M = (n+k).choose k := by simp [M,I]
  have hmpos : 0 < M := hM ▸ Nat.choose_pos (by omega)
  have hp : (0:ℝ) < M := by exact_mod_cast hmpos
  let A := (Finset.univ : Finset (Fin (n+k))).powersetCard k
  let C := calibSubsets n k
  have hCA : C ⊆ A := fun s hs => Finset.mem_powersetCard_univ.mpr (Finset.mem_powersetCard.mp hs).2
  have hC : C.card = n.choose k := by
    let e : Fin n ↪ Fin (n+k) := Fin.castAddEmb k
    have he : (Finset.univ.filter fun i : Fin (n+k) => i.val < n) = Finset.univ.map e := by
      ext i
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_map]
      exact ⟨fun hi => ⟨⟨i.val,hi⟩,Fin.ext rfl⟩,fun ⟨j,h⟩ => h ▸ j.isLt⟩
    simp [C,calibSubsets,Finset.card_powersetCard,he]
  have ha : A.card = M := by simp [A,hM]
  have fac : (M:ℝ) * n.factorial * k.factorial = (n+k).factorial := by
    rw [hM]
    exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial n k
  have fc : (C.card:ℝ) * k.factorial * (n-k).factorial = n.factorial := by
    rw [hC]
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
  have w₁ : ((k.factorial * n.factorial : ℕ):ℝ) / (n+k).factorial = 1 / M := by
    push_cast
    field_simp
    linarith only [fac]
  have w₂ : ((n.factorial^2 : ℕ):ℝ) / (((n+k).factorial * (n-k).factorial : ℕ):ℝ) = C.card / (M:ℝ) := by
    push_cast
    rw [← fac]
    field_simp
    linear_combination -fc
  let F (i : I) := L i.val
  let full (ω : Ω) := {x ∈ Λ | (∑ i, F i ω x) / M ≤ α}
  let crit (ω : Ω) (x : ℝ) := (1/(M:ℝ)) * (∑ s ∈ C, L s ω x) + B*(1-C.card/(M:ℝ))
  have comp (ω : Ω) (hb : ∀ s, s.card = k → LossBounds Λ B α (L s ω)) (x : ℝ) (hx : x ∈ Λ) :
      (∑ i, F i ω x) / M ≤ crit ω x := by
    have hsum : (∑ i, F i ω x) = ∑ s ∈ A, L s ω x :=
      (Finset.sum_subtype A (fun _ => Finset.mem_powersetCard_univ) (fun s => L s ω x)).symm
    have H := Finset.sum_le_sum (s := A \ C) (g := fun _ => B)
      (fun s hs => (hb s (Finset.mem_powersetCard_univ.mp (Finset.mem_sdiff.mp hs).1)).1 x hx)
    rw [Finset.sum_const,Finset.card_sdiff_of_subset hCA,ha,nsmul_eq_mul,Nat.cast_sub (ha ▸ Finset.card_le_card hCA)] at H
    rw [hsum, ← Finset.sum_sdiff hCA]
    dsimp only [crit]
    apply (div_le_iff₀ hp).2
    field_simp [hp.ne']
    linarith
  have hdet (ω : Ω) (hb : ∀ s : Finset (Fin (n+k)), s.card = k → LossBounds Λ B α (L s ω)) :
      sInf (full ω) ∈ full ω ∧ F t ω (lhatU Λ B α n k (fun s => L s ω)) ≤ F t ω (sInf (full ω)) := by
    have htop := hΛ.sSup_mem hΛne
    have hne : (full ω).Nonempty := by
      refine ⟨sSup Λ,htop,(div_le_iff₀ hp).2 ?_⟩
      calc
        _ ≤ ∑ _ : I, α := Finset.sum_le_sum fun i _ => (hb i.val i.prop).2
        _ = _ := by simp [M,mul_comm]
    have hc : IsRightContOn Λ (fun x => (∑ i, F i ω x) / M) := by
      intro x hx
      apply ContinuousWithinAt.div_const
      exact tendsto_finsetSum _ (fun i _ => (hrc i.val i.prop ω x hx).tendsto)
    have hmin := attain _ hc (full ω) rfl hne
    refine ⟨hmin, ?_⟩
    let S := {x ∈ Λ | crit ω x ≤ α}
    have sub : S ⊆ full ω := fun x hx => ⟨hx.1,(comp ω hb x hx.1).trans hx.2⟩
    have subΛ : full ω ⊆ Λ := fun _ h => h.1
    unfold lhatU
    rw [w₁,w₂]
    change F t ω (infOrMax Λ S) ≤ _
    unfold infOrMax
    split_ifs with hs
    · have H := csInf_mem_closure hs (hΛ.bddBelow.mono (sub.trans subΛ))
      apply hanti _ t.prop _ hmin.1 (closure_minimal (sub.trans subΛ) hΛ.isClosed H)
      exact le_csInf hs fun x hx => csInf_le (hΛ.bddBelow.mono subΛ) (sub hx)
    · exact hanti _ t.prop _ hmin.1 htop (le_csSup hΛ.bddAbove hmin.1)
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
  let Φ (i : I) (z : I → Λ → ℝ) : ENNReal :=
    ⨅ q : ℚ,
      if (∑ j : I, z j (d q)) / (M:ℝ) ≤ α then
        ENNReal.ofReal (B - z i (d q))
      else
        ENNReal.ofReal (B - z i top)
  have hmeas_eval (j : I) (x : Λ) :
      Measurable fun z : I → Λ → ℝ => z j x :=
    (measurable_pi_apply x).comp (measurable_pi_apply j)
  have hmeas_Φ (i : I) : Measurable (Φ i) := by
    refine Measurable.iInf fun q => Measurable.ite ?_ ?_ ?_
    · exact measurableSet_le
        ((Finset.univ.measurable_sum fun j _ => hmeas_eval j (d q)).div_const _)
        measurable_const
    · exact (measurable_const.sub (hmeas_eval i (d q))).ennreal_ofReal
    · exact (measurable_const.sub (hmeas_eval i top)).ennreal_ofReal
  let Z_map (ω : Ω) : I → Λ → ℝ := fun j (x : Λ) => F j ω x
  have hmeas_Z : Measurable Z_map :=
    measurable_pi_lambda _ fun j => measurable_pi_lambda _ fun x => hexch.1 j.val j.prop x.1 x.2
  have hΦ_eq (ω : Ω) (hb : ∀ s : Finset (Fin (n+k)), s.card = k → LossBounds Λ B α (L s ω)) (i : I) :
      Φ i (Z_map ω) = ENNReal.ofReal (B - F i ω (sInf (full ω))) := by
    have hmin := (hdet ω hb).1
    refine le_antisymm ?_ ?_
    · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
      have hε' : (0 : ℝ) < (ε : ℝ) := by exact_mod_cast hε
      let x := sInf (full ω)
      obtain ⟨δ,hδ,H⟩ := Metric.continuousWithinAt_iff.1 (hrc i.val i.prop ω x hmin.1) _ hε'
      obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (show x < x+δ by linarith)
      have hd := hd_sandwich hmin.1 hq.le
      have hdist : dist (d q : ℝ) x < δ := by rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hd.1)]; linarith [hd.2]
      have hv := H ⟨(d q).2,hd.1⟩ hdist
      rw [Real.dist_eq, abs_lt] at hv
      have hf : (∑ j, Z_map ω j (d q)) / (M:ℝ) ≤ α :=
        (div_le_div_of_nonneg_right (Finset.sum_le_sum fun j _ => hanti j.val j.prop ω hmin.1 (d q).2 hd.1) (by positivity)).trans hmin.2
      unfold Φ
      refine (iInf_le _ q).trans ?_
      rw [if_pos hf]
      calc
        _ ≤ ENNReal.ofReal ((B - F i ω x) + (ε:ℝ)) := ENNReal.ofReal_le_ofReal (by change B - F i ω (d q) ≤ _; linarith [hv.1])
        _ ≤ _ := by simpa [x] using ENNReal.ofReal_add_le (p := B-F i ω x) (q := (ε:ℝ))
    · apply le_iInf
      intro q
      split_ifs with hf
      · apply ENNReal.ofReal_le_ofReal
        exact sub_le_sub_left (hanti i.val i.prop ω hmin.1 (d q).2 (csInf_le (hΛ.bddBelow.mono (fun _ h => h.1 : full ω ⊆ Λ)) ⟨(d q).2,hf⟩)) B
      · exact ENNReal.ofReal_le_ofReal (sub_le_sub_left (hanti i.val i.prop ω hmin.1 htop (le_csSup hΛ.bddAbove hmin.1)) B)
  let D (i : I) := ∫⁻ ω, Φ i (Z_map ω) ∂P
  have heq (i : I) : D i = D t := by
    let J := Set.powersetCard (Fin (n+k)) k
    letI : MulAction.IsPretransitive (Equiv.Perm (Fin (n+k))) J := Set.powersetCard.isPretransitive
    obtain ⟨σ,hσ⟩ := MulAction.exists_smul_eq (Equiv.Perm (Fin (n+k))) (show J from t) (show J from i)
    let e : I ≃ I := MulAction.toPerm (β := J) σ
    have he (j : I) : (e j).val = j.val.map σ.toEmbedding := by
      change (σ • (show J from j)).val = _
      rw [Set.powersetCard.coe_smul, Finset.map_eq_image]
      rfl
    have hs (ω : Ω) : Φ t (fun j x => F (e j) ω x) = Φ i (Z_map ω) := by
      unfold Φ
      congr 1
      funext q
      dsimp only [Z_map]
      rw [Equiv.sum_comp e (fun j => F j ω (d q)),show e t = i from hσ]
    have hmap : P.map (fun ω (j : I) (x : Λ) => F (e j) ω x) = P.map Z_map := by
      simpa only [F,he,Z_map] using hexch.2 σ
    have hme : Measurable (fun ω (j : I) (x : Λ) => F (e j) ω x) :=
      measurable_pi_lambda _ fun j => measurable_pi_lambda _ fun x => hexch.1 _ (e j).prop _ x.prop
    unfold D
    simp_rw [← hs]
    rw [← lintegral_map (hmeas_Φ _) hme,hmap,lintegral_map (hmeas_Φ _) hmeas_Z]
  let m : ENNReal := M
  let c := ENNReal.ofReal (B-α)
  have hsum : ∀ᵐ ω ∂P, m*c ≤ ∑ i, Φ i (Z_map ω) := by
    filter_upwards [h5] with ω hb
    simp_rw [hΦ_eq ω hb]
    let x := sInf (full ω)
    have hm := (hdet ω hb).1
    have H := (div_le_iff₀ (hp)).1 hm.2
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => sub_nonneg.2 ((hb i.val i.prop).1 _ hm.1))]
    have R : (M:ℝ)*(B-α) ≤ ∑ i, (B - F i ω (sInf (full ω))) := by
      rw [Finset.sum_sub_distrib]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      linarith
    simpa only [m,c, ENNReal.ofReal_natCast, ENNReal.ofReal_mul (hp.le)] using ENNReal.ofReal_le_ofReal R
  have H := lintegral_mono_ae hsum
  rw [lintegral_const, measure_univ, mul_one, lintegral_finsetSum Finset.univ (f := fun i ω => Φ i (Z_map ω)) (fun i _ => (hmeas_Φ i).comp hmeas_Z)] at H
  change m*c ≤ ∑ i, D i at H
  have H' : c ≤ D t := by
    apply (ENNReal.mul_le_mul_iff_right (a := m) (by dsimp only [m]; exact_mod_cast hmpos.ne') (by simp [m])).1
    calc
      _ ≤ _ := H
      _ = _ := by simp only [heq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, m, M]
  let X (ω : Ω) := F t ω (lhatU Λ B α n k (fun s => L s ω))
  have HH : c ≤ ∫⁻ ω, ENNReal.ofReal (B-X ω) ∂P := by
    refine H'.trans (lintegral_mono_ae ?_)
    filter_upwards [h5] with ω hb
    rw [hΦ_eq ω hb]
    exact ENNReal.ofReal_le_ofReal (sub_le_sub_left (hdet ω hb).2 B)
  have HH' := EReal.coe_ennreal_le_coe_ennreal_iff.2 HH
  dsimp only [c] at HH'
  rw [EReal.coe_ennreal_ofReal, max_eq_left (by exact_mod_cast sub_nonneg.mpr hαB.le)] at HH'
  unfold upperExp
  calc
    _ ≤ (B:EReal) - ((B-α:ℝ):EReal) := EReal.sub_le_sub le_rfl HH'
    _ = _ := by norm_cast; ring

end ConformalRiskControl
