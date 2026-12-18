-- Prove2me | solution 1 for ProperEqExtensive.T57.exists_nfProperEq
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T07:30:14.444615+00:00
-- url     : https://prove2.me/submissions/35574b01-40d0-45ea-9d6a-28f4ed8474f5

import Mathlib
import Theorems.hex_2e.hex_43.Thm_ProperEqExtensive_theorem_4_2
import Theorems.hex_bd.hex_7b.Thm_ProperEqExtensive_T57_lemma_4_1_exists
import Theorems.hex_f8.hex_a6.Thm_FanGlicksberg_kakutani_fan_glicksberg

open Filter Topology

namespace ProperEqExtensive.T57.EXH

open ProperEqExtensive

theorem ex_seqPoly_le_one (T : TFDP) (x : Fin T.m → ℝ) (hx : x ∈ T.seqPoly) :
    ∀ σ, x σ ≤ 1 := by
  obtain ⟨hroot, hpar, hnn⟩ := hx
  have key : ∀ n, ∀ σ, T.depth σ = n → x σ ≤ 1 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro σ hσ
      cases hd : T.dec σ with
      | none => rw [(T.dec_eq_none_iff σ).1 hd, hroot]
      | some j =>
        have h1 : x σ ≤ x (T.parent j) := by
          rw [hpar j]
          apply Finset.single_le_sum (fun τ _ => hnn τ)
          simp [TFDP.acts, hd]
        exact h1.trans (ih _ (hσ ▸ T.depth_lt σ j hd) _ rfl)
  exact fun σ => key _ σ rfl

theorem ex_seqPoly_closed (T : TFDP) : IsClosed T.seqPoly := by
  unfold TFDP.seqPoly
  simp only [Set.ofPred_and, Set.ofPred_forall]
  refine IsClosed.inter (isClosed_eq (continuous_apply _) continuous_const) (IsClosed.inter ?_ ?_)
  · exact isClosed_iInter fun j => isClosed_eq (continuous_apply _)
      (continuous_finsetSum _ fun τ _ => continuous_apply τ)
  · exact isClosed_iInter fun σ => isClosed_le continuous_const (continuous_apply σ)

theorem ex_seqPoly_convex (T : TFDP) : Convex ℝ T.seqPoly := by
  intro x hx y hy a b ha hb hab
  obtain ⟨hx1, hx2, hx3⟩ := hx
  obtain ⟨hy1, hy2, hy3⟩ := hy
  refine ⟨?_, ?_, ?_⟩
  · simp [hx1, hy1, hab]
  · intro j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hx2 j, hy2 j]
  · intro σ
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hx3 σ)) (mul_nonneg hb (hy3 σ))

theorem ex_ustar_lip (T : TFDP) (σ : Fin T.m) (u v : Fin T.m → ℝ) :
    T.ustar u σ ≤ T.ustar v σ + ∑ k, |u k - v k| := by
  unfold TFDP.ustar
  rcases ({x | x ∈ T.seqPoly ∧ x σ = 1} : Set (Fin T.m → ℝ)).eq_empty_or_nonempty with hF | hF
  · rw [hF]; simp only [Set.image_empty, Real.sSup_empty, zero_add]
    exact Finset.sum_nonneg fun k _ => abs_nonneg _
  · have hb : ∀ x ∈ ({x | x ∈ T.seqPoly ∧ x σ = 1} : Set (Fin T.m → ℝ)), ∀ k, |x k| ≤ 1 :=
      fun x hx k => abs_le.mpr ⟨by linarith [hx.1.2.2 k], ex_seqPoly_le_one T x hx.1 k⟩
    apply csSup_le (hF.image _)
    rintro _ ⟨x, hx, rfl⟩
    have hbdd : BddAbove ((fun x => ip v x) '' {x | x ∈ T.seqPoly ∧ x σ = 1}) := by
      refine ⟨∑ k, |v k|, ?_⟩
      rintro _ ⟨y, hy, rfl⟩
      unfold ip
      apply Finset.sum_le_sum
      intro k _
      calc v k * y k ≤ |v k * y k| := le_abs_self _
        _ = |v k| * |y k| := abs_mul _ _
        _ ≤ |v k| * 1 := by gcongr; exact hb y hy k
        _ = |v k| := mul_one _
    have hle : ip u x ≤ ip v x + ∑ k, |u k - v k| := by
      unfold ip
      rw [← sub_le_iff_le_add', ← Finset.sum_sub_distrib]
      apply Finset.sum_le_sum
      intro k _
      rw [← sub_mul]
      calc (u k - v k) * x k ≤ |(u k - v k) * x k| := le_abs_self _
        _ = |u k - v k| * |x k| := abs_mul _ _
        _ ≤ |u k - v k| * 1 := by gcongr; exact hb x hx k
        _ = _ := mul_one _
    exact hle.trans (add_le_add_left (le_csSup hbdd ⟨x, hx, rfl⟩) _)

theorem ex_ustar_continuous (T : TFDP) (σ : Fin T.m) : Continuous (fun u => T.ustar u σ) := by
  rw [continuous_iff_continuousAt]; intro u0
  have hg : Tendsto (fun u : Fin T.m → ℝ => ∑ k, |u k - u0 k|) (𝓝 u0) (𝓝 0) := by
    have : Continuous (fun u : Fin T.m → ℝ => ∑ k, |u k - u0 k|) := by fun_prop
    simpa using this.tendsto u0
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun u => ?_) hg
  rw [Real.norm_eq_abs, abs_le]
  have e : ∑ k, |u0 k - u k| = ∑ k, |u k - u0 k| :=
    Finset.sum_congr rfl fun k _ => abs_sub_comm _ _
  have h1 := ex_ustar_lip T σ u0 u
  have h2 := ex_ustar_lip T σ u u0
  constructor <;> linarith

theorem ex_uvec_continuous (Γ : EFG) (i : Fin Γ.n) :
    Continuous (fun x : Γ.Profile => Γ.uvec i x) := by
  apply continuous_pi; intro σ
  unfold EFG.uvec
  apply continuous_list_sum
  intro t _
  fun_prop

def ex_Phi (Γ : EFG) (ε : ℝ) (x : Γ.Profile) : Set Γ.Profile :=
  {y | ∀ i, (Γ.T i).IsSeqProperBRFloor (Γ.uvec i x) ε (y i)}

theorem ex_graph (Γ : EFG) (ε : ℝ) (xn : ℕ → Γ.Profile) (x : Γ.Profile)
    (hx : Tendsto xn atTop (𝓝 x)) (yn : ℕ → Γ.Profile) (hy : ∀ n, yn n ∈ ex_Phi Γ ε (xn n))
    (y : Γ.Profile) (hyl : Tendsto yn atTop (𝓝 y)) : y ∈ ex_Phi Γ ε x := by
  intro i
  have hyi : ∀ σ, Tendsto (fun n => yn n i σ) atTop (𝓝 (y i σ)) := fun σ =>
    tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hyl i) σ
  refine ⟨?_, ?_, ?_⟩
  · exact (ex_seqPoly_closed _).mem_of_tendsto (((continuous_apply i).tendsto y).comp hyl)
      (Eventually.of_forall fun n => (hy n i).1)
  · intro σ
    exact ge_of_tendsto (hyi σ) (Eventually.of_forall fun n => (hy n i).2.1 σ)
  · intro σ σ' hlt
    have hc : Continuous (fun z : Γ.Profile =>
        (Γ.T i).ustar (Γ.uvec i z) σ' - (Γ.T i).ustar (Γ.uvec i z) σ) :=
      ((ex_ustar_continuous _ σ').comp (ex_uvec_continuous Γ i)).sub
        ((ex_ustar_continuous _ σ).comp (ex_uvec_continuous Γ i))
    have hev : ∀ᶠ n in atTop,
        0 < (Γ.T i).ustar (Γ.uvec i (xn n)) σ' - (Γ.T i).ustar (Γ.uvec i (xn n)) σ :=
      ((hc.tendsto x).comp hx).eventually (lt_mem_nhds (sub_pos.2 hlt))
    exact le_of_tendsto_of_tendsto (hyi σ) ((hyi σ').const_mul ε)
      (hev.mono fun n hn => (hy n i).2.2 σ σ' (sub_pos.1 hn))

theorem ex_K_compact (Γ : EFG) : IsCompact {x : Γ.Profile | ∀ i, x i ∈ (Γ.T i).seqPoly} := by
  apply IsCompact.of_isClosed_subset (isCompact_univ_pi fun i =>
    isCompact_univ_pi fun σ => isCompact_Icc (a := (0:ℝ)) (b := 1))
  · have : {x : Γ.Profile | ∀ i, x i ∈ (Γ.T i).seqPoly} =
        ⋂ i, (fun x : Γ.Profile => x i) ⁻¹' (Γ.T i).seqPoly := by ext; simp
    rw [this]
    exact isClosed_iInter fun i => (ex_seqPoly_closed _).preimage (continuous_apply i)
  · intro x hx
    simp only [Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Icc]
    intro i σ
    exact ⟨(hx i).2.2 σ, ex_seqPoly_le_one _ _ (hx i) σ⟩

theorem ex_fixed (Γ : EFG) (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 2 / 3) :
    ∃ x : Γ.Profile, (∀ i, x i ∈ (Γ.T i).seqPoly) ∧ Γ.IsEpsSeqProperEq ε x := by
  have hne : ∀ x : Γ.Profile, (ex_Phi Γ ε x).Nonempty := by
    intro x
    choose y hy using fun i => lemma_4_1_exists (Γ.T i) (Γ.uvec i x) ε hε hε1
    exact ⟨y, fun i => ⟨(hy i).1.1, (hy i).2, (hy i).1.2.2⟩⟩
  have hsub : ∀ x, ex_Phi Γ ε x ⊆ {x : Γ.Profile | ∀ i, x i ∈ (Γ.T i).seqPoly} :=
    fun x y hy i => (hy i).1
  have hKc := ex_K_compact Γ
  have hKne : ({x : Γ.Profile | ∀ i, x i ∈ (Γ.T i).seqPoly}).Nonempty := (hne 0).mono (hsub 0)
  have hKconv : Convex ℝ {x : Γ.Profile | ∀ i, x i ∈ (Γ.T i).seqPoly} := by
    intro x hx y hy a b ha hb hab i
    exact ex_seqPoly_convex _ (hx i) (hy i) ha hb hab
  have hconv : ∀ x, Convex ℝ (ex_Phi Γ ε x) := by
    intro x y hy z hz a b ha hb hab i
    refine ⟨ex_seqPoly_convex _ (hy i).1 (hz i).1 ha hb hab, fun σ => ?_, fun σ σ' h => ?_⟩
    · have h1 := (hy i).2.1 σ
      have h2 := (hz i).2.1 σ
      show _ ≤ a * y i σ + b * z i σ
      have hc : (ε / 2) ^ (Γ.T i).m = a * (ε / 2) ^ (Γ.T i).m + b * (ε / 2) ^ (Γ.T i).m := by
        rw [← add_mul, hab, one_mul]
      nlinarith [mul_le_mul_of_nonneg_left h1 ha, mul_le_mul_of_nonneg_left h2 hb]
    · have h1 := (hy i).2.2 σ σ' h
      have h2 := (hz i).2.2 σ σ' h
      show a * y i σ + b * z i σ ≤ ε * (a * y i σ' + b * z i σ')
      nlinarith [mul_le_mul_of_nonneg_left h1 ha, mul_le_mul_of_nonneg_left h2 hb]
  have hclosed : ∀ x, IsClosed (ex_Phi Γ ε x) := fun x =>
    isSeqClosed_iff_isClosed.mp fun yn y hy hyl =>
      ex_graph Γ ε (fun _ => x) x tendsto_const_nhds yn hy y hyl
  have hat : ∀ x, UpperHemicontinuousAt (ex_Phi Γ ε) x := fun x =>
    UpperHemicontinuousAt.of_sequences hKc.isSeqCompact (Eventually.of_forall hsub)
      (fun xn hx yn hy y hyl => ex_graph Γ ε xn x hx yn hy y hyl)
  have huhc : UpperHemicontinuousOn (ex_Phi Γ ε) {x : Γ.Profile | ∀ i, x i ∈ (Γ.T i).seqPoly} :=
    fun x _ => (hat x).upperHemicontinuousWithinAt _
  obtain ⟨x, hxK, hxx⟩ := FanGlicksberg.kakutani_fan_glicksberg _ hKne hKc hKconv (ex_Phi Γ ε)
    huhc (fun x _ => hsub x) (fun x _ => hne x) (fun x _ => hconv x) (fun x _ => hclosed x)
  refine ⟨x, hxK, fun i => ⟨(hxx i).1, fun σ => lt_of_lt_of_le (by positivity) ((hxx i).2.1 σ),
    (hxx i).2.2⟩⟩

theorem ex_main (Γ : EFG) : ∃ x : Γ.Profile, Γ.IsNFProperEqPoint x := by
  have hε : ∀ t : ℕ, (0:ℝ) < 1 / ((t:ℝ) + 2) ∧ 1 / ((t:ℝ) + 2) ≤ 2 / 3 := by
    intro t
    have : (0:ℝ) ≤ t := t.cast_nonneg
    refine ⟨by positivity, ?_⟩
    rw [div_le_iff₀ (by positivity)]
    linarith
  choose xs hxsK hxs using fun t : ℕ => ex_fixed Γ _ (hε t).1 (hε t).2
  obtain ⟨xstar, _, φ, hφ, hlim⟩ := (ex_K_compact Γ).tendsto_subseq hxsK
  have h1 : Tendsto (fun t : ℕ => 1 / ((t:ℝ) + 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
  exact ⟨xstar, ((ProperEqExtensive.theorem_4_2).2 Γ xstar).1
    ⟨xs ∘ φ, fun t => 1 / ((φ t : ℝ) + 2), fun t => (hε _).1, h1.comp hφ.tendsto_atTop, hlim,
      fun t => hxs (φ t)⟩⟩

end ProperEqExtensive.T57.EXH

open ProperEqExtensive

theorem solution (Γ : EFG) : ∃ x : Γ.Profile, Γ.IsNFProperEqPoint x :=
  ProperEqExtensive.T57.EXH.ex_main Γ
