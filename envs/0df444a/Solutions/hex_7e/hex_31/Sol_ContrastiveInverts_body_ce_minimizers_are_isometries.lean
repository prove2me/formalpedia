-- Prove2me | solution 1 for ContrastiveInverts.body_ce_minimizers_are_isometries
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T18:41:33.833441+00:00
-- url     : https://prove2.me/submissions/fe795ecd-affd-4878-8be6-227c807ad186

import Mathlib
import Definitions.hex_21.hex_1f.Def_ContrastiveInverts_Basic

open MeasureTheory Filter Topology

namespace ContrastiveInverts

theorem _root_.solution {N : ℕ} (Z Z' : Set (Vec N))
    (hZ : IsConvexBody Z) (hZ' : IsConvexBody Z') (lam τ : ℝ) (hlam : 0 < lam) (hτ : 0 < τ)
    (δ : Vec N → Vec N → ℝ) (hδ : IsNormSemimetric δ) (H : Set (Vec N → Vec N))
    (hH : ∀ h' ∈ H, (∀ z ∈ Z, h' z ∈ Z') ∧ AEMeasurable h' (volume.restrict Z))
    (hflex : ∃ h₀ ∈ H, ∀ z ∈ Z, ∀ z' ∈ Z, bodyModelCond τ δ Z h₀ z z' = expCond lam δ Z z z')
    (h : Vec N → Vec N) (hh : h ∈ H) (hcont : ContinuousOn h Z)
    (hmin : ∀ z ∈ Z, ∀ h' ∈ H,
      bodyCondCrossEntropy lam δ τ δ Z h z ≤ bodyCondCrossEntropy lam δ τ δ Z h' z) :
    ∀ z ∈ Z, ∀ z' ∈ Z, lam * τ * δ z z' = δ (h z) (h z') := by
  classical
  obtain ⟨ν,j,hn,hj,hd⟩ := hδ
  have nneg (x : Vec N) : ν (-x) = ν x := by simpa using hn.smul (-1) x
  have nz := (hn.eq_zero_iff 0).2 rfl
  have nn (x : Vec N) : 0 ≤ ν x := by
    have hh := hn.add_le x (-x)
    rw [add_neg_cancel, nz, nneg] at hh
    linarith
  have cv : ConvexOn ℝ Set.univ ν := by
    refine ⟨convex_univ, ?_⟩
    intro x hx y hy a b ha hb hab
    simpa [hn.smul, abs_of_nonneg ha, abs_of_nonneg hb] using hn.add_le (a • x) (b • y)
  have cn : Continuous ν := continuousOn_univ.mp (cv.continuousOn isOpen_univ)
  have cd : Continuous (fun p : Vec N × Vec N => δ p.1 p.2) := by
    simp only [hd]
    apply ContinuousOn.comp_continuous hj.2.1 (cn.comp (continuous_fst.sub continuous_snd))
    exact fun x => nn _
  have sym (x y : Vec N) : δ x y = δ y x := by rw [hd, hd, ← neg_sub x y, nneg]
  have diag (x : Vec N) : δ x x = 0 := by simp [hd, nz, hj.2.2]
  have mass : 0 < volume Z := (IsOpen.measure_pos (μ := volume) isOpen_interior hZ.2.2).trans_le (measure_mono interior_subset)
  obtain ⟨h₀,h₀H,he⟩ := hflex
  intro z hz
  let P := expCond lam δ Z z
  let Q := bodyModelCond τ δ Z h z
  let a := expConst lam δ Z z
  let b := bodyModelConst τ δ Z h z
  have c₁ : ContinuousOn (fun w => Real.exp (-lam * δ w z)) Z :=
    (continuous_const.mul (cd.comp (continuous_id.prodMk continuous_const))).rexp.continuousOn
  have c₂ : ContinuousOn (fun w => Real.exp (-δ (h w) (h z) / τ)) Z :=
    (((cd.continuousOn.comp (hcont.prodMk continuousOn_const) (Set.mapsTo_univ _ _)).neg.div_const τ)).rexp
  have posint (k : Vec N → ℝ) (ck : ContinuousOn k Z) (pk : ∀ w, 0 < k w) : 0 < ∫ w in Z, k w := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun x => (pk x).le) (ck.integrableOn_compact hZ.2.1)]
    simpa [Function.support, fun x => (pk x).ne'] using mass
  have aequ : a = ∫ w in Z, Real.exp (-lam * δ w z) :=
    setIntegral_congr_fun hZ.2.1.measurableSet (fun w _ => by simp only [sym z w])
  have ap : 0 < a := aequ ▸ posint _ c₁ (fun _ => Real.exp_pos _)
  have bp : 0 < b := posint _ c₂ (fun _ => Real.exp_pos _)
  have cp : ContinuousOn P Z := c₁.div_const a
  have cq : ContinuousOn Q Z := c₂.div_const b
  have pp (w) : 0 < P w := div_pos (Real.exp_pos _) ap
  have qp (w) : 0 < Q w := div_pos (Real.exp_pos _) bp
  have ip : ∫ w in Z, P w = 1 := by
    change (∫ w in Z, Real.exp (-lam * δ w z) / a) = 1
    rw [integral_div, ← aequ, div_self ap.ne']
  have iq : ∫ w in Z, Q w = 1 := by
    change (∫ w in Z, Real.exp (-δ (h w) (h z) / τ) / b) = 1
    rw [integral_div]
    exact div_self bp.ne'
  let L := fun w => P w * -Real.log (Q w)
  let E := fun w => P w * -Real.log (P w)
  have cL : ContinuousOn L Z := cp.mul ((cq.log fun w _ => (qp w).ne').neg)
  have cE : ContinuousOn E Z := cp.mul ((cp.log fun w _ => (pp w).ne').neg)
  have minloss : (∫ w in Z, L w) ≤ ∫ w in Z, E w := by
    apply (hmin z hz h₀ h₀H).trans_eq
    exact setIntegral_congr_fun hZ.2.1.measurableSet fun w hw => by simp [E,P,he z hz w hw]
  let D := fun w => L w - E w + (Q w - P w)
  have cD : ContinuousOn D Z := (cL.sub cE).add (cq.sub cp)
  have formula (w) : D w = P w * ((Q w / P w - 1) - Real.log (Q w / P w)) := by
    dsimp [D,L,E]
    rw [Real.log_div (qp w).ne' (pp w).ne']
    field_simp [(pp w).ne']
    <;> ring
  have dpos (w) (hne : Q w ≠ P w) : 0 < D w := by
    rw [formula]
    exact mul_pos (pp w) (sub_pos.mpr (Real.log_lt_sub_one_of_pos (div_pos (qp w) (pp w)) (fun he => hne ((div_eq_one_iff_eq (pp w).ne').1 he))))
  have dn (w) : 0 ≤ D w := by
    by_cases he : Q w = P w
    · simp [D,L,E,he]
    · exact (dpos w he).le
  have idz : (∫ w in Z, D w) = 0 := by
    apply le_antisymm _ (integral_nonneg dn)
    change (∫ w in Z, (L - E) w + (Q - P) w) ≤ 0
    rw [integral_add ((cL.sub cE).integrableOn_compact hZ.2.1) ((cq.sub cp).integrableOn_compact hZ.2.1)]
    simp only [Pi.sub_apply]
    rw [integral_sub (cL.integrableOn_compact hZ.2.1) (cE.integrableOn_compact hZ.2.1),
      integral_sub (cq.integrableOn_compact hZ.2.1) (cp.integrableOn_compact hZ.2.1), ip, iq]
    linarith
  have da := (integral_eq_zero_iff_of_nonneg dn (cD.integrableOn_compact hZ.2.1)).1 idz
  have dz := Measure.eqOn_of_ae_eq da cD continuousOn_const (by
    rw [hZ.1.closure_interior_eq_closure_of_nonempty_interior hZ.2.2]
    exact subset_closure)
  have eq (w) (hw : w ∈ Z) : Q w = P w := by
    by_contra hn
    exact (dpos w hn).ne' (dz hw)
  have hab := eq z hz
  change Real.exp (-δ (h z) (h z) / τ) / b = Real.exp (-lam * δ z z) / a at hab
  simp [diag] at hab
  have ba : b = a := by simpa using hab
  intro w hw
  have e := eq w hw
  change Real.exp (-δ (h w) (h z) / τ) / b = Real.exp (-lam * δ w z) / a at e
  rw [ba] at e
  have ee := Real.exp_injective ((div_left_inj' ap.ne').mp e)
  rw [sym w z, sym (h w) (h z)] at ee
  field_simp [hτ.ne'] at ee
  linarith

end ContrastiveInverts
