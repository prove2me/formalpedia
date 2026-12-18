-- Prove2me | solution 1 for SatisficingTS.tsum_condMutualInfo_le_mutualInfo
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-18T00:46:16.956+00:00
-- url     : https://prove2.me/submissions/e4c771d3-43d9-4393-9ea5-6fe58d1502c9

import Mathlib
import Definitions.hex_ab.hex_ae.Def_ThompsonTutorial_InfoRatio_mutualInfo
import Definitions.hex_c2.hex_e7.Def_ThompsonTutorial_InfoRatio_condMutualInfo
import Definitions.hex_7d.hex_65.Def_SatisficingTS_IsModel
import Definitions.hex_ea.hex_7c.Def_SatisficingTS_IsBenchmark
import Definitions.hex_0f.hex_e3.Def_SatisficingTS_obs
import Definitions.hex_ee.hex_39.Def_SatisficingTS_hist
open MeasureTheory ProbabilityTheory ThompsonTutorial.InfoRatio
open scoped ENNReal

open scoped ProbabilityTheory
open SatisficingTS InformationTheory
noncomputable section
namespace History

section Model
variable {Ω Θ 𝒲 Ξ 𝒵 𝒜 𝒴 : Type*} [MeasurableSpace Ω] [MeasurableSpace Θ] [MeasurableSpace 𝒲]
    [MeasurableSpace Ξ] [MeasurableSpace 𝒵] [MeasurableSpace 𝒜] [MeasurableSpace 𝒴]
    {P : Measure Ω} {θ : Ω → Θ} {W : ℕ → Ω → 𝒲} {ξ : Ω → Ξ} {g : 𝒜 → Θ → 𝒲 → 𝒴}
    {ψ : (t : ℕ) → (Fin t → 𝒜 × 𝒴) → Ξ → 𝒜} {ζ : Ω → 𝒵} {f : Θ → 𝒵 → 𝒜}

lemma mhist (m : IsModel P θ W ξ g ψ)
    {D : Type*} [MeasurableSpace D] {z : D → Θ} {w : ℕ → D → 𝒲} {x : D → Ξ}
    (hz : Measurable z) (hw : ∀ t, Measurable (w t)) (hx : Measurable x) (n : ℕ) :
    Measurable (hist ψ g z w x n) := by
  suffices ∀ t, Measurable (obs ψ g z w x t) from measurable_pi_lambda _ fun i => this i
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    have hp : Measurable (hist ψ g z w x t) := measurable_pi_lambda _ fun i => ih i i.isLt
    have ha := (m.measurable_psi t).comp (hp.prodMk hx)
    conv => arg 1; ext a; rw [obs]
    exact ha.prodMk (m.measurable_g.comp (ha.prodMk (hz.prodMk (hw t))))

lemma indep (m : IsModel P θ W ξ g ψ) (b : IsBenchmark P θ W ξ ζ f) (n : ℕ) :
    IndepFun ζ (fun a => (θ a, hist ψ g θ W ξ n a)) P := by
  let D := Θ × (ℕ → 𝒲) × Ξ
  let z : D → Θ := Prod.fst
  let w : ℕ → D → 𝒲 := fun t d => d.2.1 t
  let x : D → Ξ := fun d => d.2.2
  let d : Ω → D := fun a => (θ a, (fun t => W t a), ξ a)
  have hz : Measurable z := measurable_fst
  have hw : ∀ t, Measurable (w t) := fun t =>
    (measurable_pi_apply t).comp (measurable_fst.comp measurable_snd)
  have hx : Measurable x := measurable_snd.comp measurable_snd
  have e : (fun a => (θ a, hist ψ g θ W ξ n a)) =
      (fun u => (z u, hist ψ g z w x n u)) ∘ d := by
    funext a
    have eq : ∀ t, obs ψ g θ W ξ t a = obs ψ g z w x t (d a) := by
      intro t
      induction t using Nat.strong_induction_on with
      | h t ih =>
        have h : (fun i : Fin t => obs ψ g θ W ξ i a) =
            (fun i : Fin t => obs ψ g z w x i (d a)) := funext fun i => ih i i.isLt
        conv => lhs; rw [obs, h]
        conv => rhs; rw [obs]
    exact Prod.ext rfl (funext fun i => eq i)
  rw [e]
  exact b.2.2.comp measurable_id (hz.prodMk (mhist m hz hw hx n))
end Model

lemma same {X : Type*} [MeasurableSpace X] {μ ν : Measure X}
    (h : ∀ G : X → ℝ≥0∞, Measurable G → ∫⁻ a, G a ∂μ = ∫⁻ a, G a ∂ν) : μ = ν := by
  ext s hs
  simpa [lintegral_indicator hs] using
    h (s.indicator (fun _ => 1)) (measurable_const.indicator hs)

variable {Ω A C B D : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
  [MeasurableSpace C] [MeasurableSpace B] [StandardBorelSpace B] [Nonempty B]
  [MeasurableSpace D] {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → C}
  {V : Ω → B} {R : Ω → D} {F : C → D → A}

lemma joint (hz : Measurable Z) (hv : Measurable V) (hr : Measurable R)
    (hf : Measurable (fun p : C × D => F p.1 p.2))
    (hi : IndepFun R (fun a => (Z a, V a)) P) :
    P.map (fun a => ((F (Z a) (R a), Z a), V a)) =
      (P.map (fun a => (F (Z a) (R a), Z a))) ⊗ₘ
        (condDistrib V Z P).comap Prod.snd measurable_snd := by
  let L : D × C × B → (A × C) × B := fun p => ((F p.2.1 p.1, p.2.1), p.2.2)
  let M : D × C → A × C := fun p => (F p.2 p.1, p.2)
  have hl : Measurable L :=
    ((hf.comp ((measurable_fst.comp measurable_snd).prodMk measurable_fst)).prodMk
      (measurable_fst.comp measurable_snd)).prodMk (measurable_snd.comp measurable_snd)
  have hm : Measurable M := (hf.comp measurable_swap).prodMk measurable_snd
  have h1 := hi.map_prod_eq_prod_map_map hr.aemeasurable (hz.prodMk hv).aemeasurable
  have h2 := (hi.comp measurable_id measurable_fst).map_prod_eq_prod_map_map
    hr.aemeasurable hz.aemeasurable
  change P.map (fun a => (R a, Z a)) = (P.map R).prod (P.map Z) at h2
  change P.map (L ∘ fun a => (R a, Z a, V a)) =
    (P.map (M ∘ fun a => (R a, Z a))) ⊗ₘ _
  rw [← Measure.map_map hl (hr.prodMk (hz.prodMk hv)), h1,
      ← Measure.map_map hm (hr.prodMk hz), h2, ← compProd_map_condDistrib hv.aemeasurable]
  apply same
  intro G hG
  erw [lintegral_map hG hl, lintegral_prod _ (hG.comp hl).aemeasurable,
      Measure.lintegral_compProd hG, lintegral_map _ hm, lintegral_prod]
  · apply lintegral_congr
    intro d
    rw [Measure.lintegral_compProd]
    · rfl
    · exact hG.comp (hl.comp (measurable_const.prodMk measurable_id))
  · exact ((Measurable.lintegral_kernel_prod_right (κ := (condDistrib V Z P).comap (@Prod.snd A C) (by fun_prop)) (f := fun p b => G (p,b)) hG).comp hm).aemeasurable
  · exact Measurable.lintegral_kernel_prod_right hG

lemma proc {U : Ω → A} (hu : Measurable U) (hz : Measurable Z) (hv : Measurable V)
    (hj : P.map (fun a => ((U a, Z a), V a)) =
      (P.map (fun a => (U a, Z a))) ⊗ₘ
        (condDistrib V Z P).comap Prod.snd measurable_snd) :
    mutualInfo P U V ≤ mutualInfo P U Z := by
  let K : Kernel (A × C) B := (condDistrib V Z P).comap Prod.snd measurable_snd
  let π : (A × C) × B → A × B := fun p => (p.1.1, p.2)
  have hp : Measurable π := (measurable_fst.comp measurable_fst).prodMk measurable_snd
  have e : (((P.map U).prod (P.map Z)) ⊗ₘ K).map π = (P.map U).prod (P.map V) := by
    apply same
    intro G hG
    rw [lintegral_map hG hp, Measure.lintegral_compProd, lintegral_prod, lintegral_prod G]
    · apply lintegral_congr
      intro u
      have hm : Measurable (fun p : C × B => G (u, p.2)) :=
        hG.comp (measurable_const.prodMk measurable_snd)
      have h := Measure.lintegral_compProd (μ := P.map Z) (κ := condDistrib V Z P) hm
      rw [compProd_map_condDistrib hv.aemeasurable, lintegral_map hm (hz.prodMk hv)] at h
      rw [lintegral_map _ hv]
      · exact h.symm
      · exact hG.comp (measurable_const.prodMk measurable_id)
    · exact hG.aemeasurable
    · apply Measurable.aemeasurable
      apply Measurable.lintegral_kernel_prod_right
      exact hG.comp hp
    · exact hG.comp hp
  have h := (klDiv_map_le ((P.map (fun a => (U a,Z a))) ⊗ₘ K)
    (((P.map U).prod (P.map Z)) ⊗ₘ K) hp).trans_eq (klDiv_compProd_left _ _ _)
  rw [e, show (P.map (fun a => (U a, Z a))) ⊗ₘ K = _ from hj.symm,
    Measure.map_map hp ((hu.prodMk hz).prodMk hv)] at h
  exact h

lemma chain [StandardBorelSpace A] [Nonempty A] {U : Ω → A}
    (hu : Measurable U) (hz : Measurable Z) (hv : Measurable V) :
    mutualInfo P U Z + condMutualInfo P U V Z ≤ mutualInfo P U (fun a => (Z a,V a)) := by
  let K : Kernel (A × C) B := (condDistrib V Z P).comap Prod.snd measurable_snd
  let L := condDistrib V (fun a => (U a,Z a)) P
  let μ := P.map (fun a => (U a,Z a))
  let ν := (P.map U).prod (P.map Z)
  let ι : A × C × B → (A × C) × B := fun p => ((p.1,p.2.1),p.2.2)
  have hm : Measurable ι := (measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk
    (measurable_snd.comp measurable_snd)
  have h1 : ((P.map U).prod (P.map fun a => (Z a,V a))).map ι = ν ⊗ₘ K := by
    rw [← compProd_map_condDistrib hv.aemeasurable]
    apply same
    intro G hG
    unfold ν
    rw [lintegral_map hG hm, lintegral_prod, Measure.lintegral_compProd hG, lintegral_prod]
    · apply lintegral_congr
      intro u
      rw [Measure.lintegral_compProd]
      · rfl
      · exact (hG.comp hm).comp (measurable_const.prodMk measurable_id)
    · apply Measurable.aemeasurable
      apply Measurable.lintegral_kernel_prod_right
      exact hG
    · exact (hG.comp hm).aemeasurable
  have h2 : μ ⊗ₘ L = P.map (fun a => ((U a,Z a),V a)) := compProd_map_condDistrib hv.aemeasurable
  have h3 : klDiv (μ ⊗ₘ L) (ν ⊗ₘ K) ≤ mutualInfo P U (fun a => (Z a,V a)) := by
    have h := klDiv_map_le (P.map (fun a => (U a,Z a,V a)))
      ((P.map U).prod (P.map fun a => (Z a,V a))) hm
    rw [h1, Measure.map_map hm (hu.prodMk (hz.prodMk hv))] at h
    rw [h2]
    exact h
  refine le_trans ?_ h3
  rw [klDiv_compProd_eq_add]
  refine add_le_add le_rfl ?_
  let π : (A × C) × B → C × A × B := fun p => (p.1.2,p.1.1,p.2)
  have hp : Measurable π := (measurable_snd.comp measurable_fst).prodMk
    ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have e : P.map (fun a => (U a,Z a)) = ((P.map Z) ⊗ₘ condDistrib U Z P).map Prod.swap := by
    rw [compProd_map_condDistrib hu.aemeasurable, Measure.map_map measurable_swap (hz.prodMk hu)]
    rfl
  have h4 : (μ ⊗ₘ K).map π = P.map Z ⊗ₘ (condDistrib U Z P ×ₖ condDistrib V Z P) := by
    unfold μ K
    rw [e]
    apply same
    intro G hG
    rw [lintegral_map hG hp, Measure.lintegral_compProd,
      lintegral_map _ measurable_swap, Measure.lintegral_compProd, Measure.lintegral_compProd hG]
    · apply lintegral_congr
      intro z
      rw [Kernel.prod_apply, lintegral_prod]
      · rfl
      · exact (hG.comp (measurable_const.prodMk measurable_id)).aemeasurable
    · apply Measurable.lintegral_kernel_prod_right (κ :=
        (condDistrib V Z P).comap Prod.fst (by fun_prop))
      exact hG.comp (measurable_fst.comp measurable_fst |>.prodMk
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
    · apply Measurable.lintegral_kernel_prod_right
      exact hG.comp hp
    · exact hG.comp hp
  
  have h := klDiv_map_le (μ ⊗ₘ L) (μ ⊗ₘ K) hp
  rw [h4,h2,Measure.map_map hp ((hu.prodMk hz).prodMk hv)] at h
  rw [h2]
  exact h

lemma project {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {U : Ω → A} {H : Ω → X} (hu : Measurable U) (hh : Measurable H)
    (f : X → Y) (hf : Measurable f) :
    mutualInfo P U (f ∘ H) ≤ mutualInfo P U H := by
  have m : Measurable (Prod.map (@id A) f) := measurable_id.prodMap hf
  have h := klDiv_map_le (P.map fun a => (U a,H a)) ((P.map U).prod (P.map H)) m
  rw [Measure.map_map m (hu.prodMk hh), ← Measure.map_prod_map _ _ measurable_id hf,
    Measure.map_id, Measure.map_map hf hh] at h
  exact h

lemma budget [StandardBorelSpace A] [Nonempty A] {U : Ω → A} (hu : Measurable U)
    (O : ℕ → Ω → B) (H : (t : ℕ) → Ω → Fin t → B) (he : ∀ t a i, H t a i = O i a)
    (hh : ∀ t, Measurable (H t)) (n : ℕ) :
    ∑ t ∈ Finset.range n, condMutualInfo P U (O t) (H t) ≤ mutualInfo P U (H n) := by
  induction n with
  | zero => rw [Finset.range_zero, Finset.sum_empty]; exact bot_le
  | succ n ih =>
    have ho : Measurable (O n) := by
      have e : O n = fun a => H (n+1) a (Fin.last n) := funext fun a => (he (n+1) a (Fin.last n)).symm
      rw [e]
      exact (measurable_pi_apply _).comp (hh _)
    rw [Finset.sum_range_succ]
    refine (add_le_add ih le_rfl).trans ((chain hu (hh n) ho).trans ?_)
    let drop : (Fin (n+1) → B) → (Fin n → B) × B :=
      fun v => ((fun i => v i.castSucc),v (Fin.last n))
    have hd : Measurable drop :=
      (measurable_pi_lambda _ fun i : Fin n => measurable_pi_apply i.castSucc).prodMk
        (measurable_pi_apply _)
    have e : (fun a => (H n a,O n a)) = drop ∘ H (n+1) := by
      funext a
      exact Prod.ext (funext fun i => (he n a i).trans (he _ a i.castSucc).symm)
        (he _ a (Fin.last n)).symm
    rw [e]
    exact project hu (hh _) drop hd

end History
open History

theorem solution
    {Ω Θ 𝒲 Ξ 𝒵 𝒜 𝒴 : Type*} [MeasurableSpace Ω] [MeasurableSpace Θ] [MeasurableSpace 𝒲]
    [MeasurableSpace Ξ] [MeasurableSpace 𝒵]
    [MeasurableSpace 𝒜] [StandardBorelSpace 𝒜] [Nonempty 𝒜]
    [MeasurableSpace 𝒴] [StandardBorelSpace 𝒴] [Nonempty 𝒴]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (θ : Ω → Θ) (W : ℕ → Ω → 𝒲) (ξ : Ω → Ξ) (g : 𝒜 → Θ → 𝒲 → 𝒴)
    (ψ : (t : ℕ) → (Fin t → 𝒜 × 𝒴) → Ξ → 𝒜) (hmodel : IsModel P θ W ξ g ψ)
    (ζ : Ω → 𝒵) (f : Θ → 𝒵 → 𝒜) (hbench : IsBenchmark P θ W ξ ζ f) :
    ∑' t, condMutualInfo P (fun ω => f (θ ω) (ζ ω)) (obs ψ g θ W ξ t) (hist ψ g θ W ξ t) ≤
      mutualInfo P (fun ω => f (θ ω) (ζ ω)) θ := by
  rw [ENNReal.tsum_eq_iSup_nat]
  refine iSup_le fun n => ?_
  have hz := hmodel.measurable_theta
  have hh := mhist hmodel hz hmodel.measurable_W hmodel.measurable_xi
  have hu : Measurable (fun a => f (θ a) (ζ a)) := hbench.2.1.comp (hz.prodMk hbench.1)
  have hj := joint (F := f) hz (hh n) hbench.1 hbench.2.1 (indep hmodel hbench n)
  exact (budget hu (obs ψ g θ W ξ) (hist ψ g θ W ξ) (fun _ _ _ => rfl) hh n).trans
    (proc hu hz (hh n) hj)

end
