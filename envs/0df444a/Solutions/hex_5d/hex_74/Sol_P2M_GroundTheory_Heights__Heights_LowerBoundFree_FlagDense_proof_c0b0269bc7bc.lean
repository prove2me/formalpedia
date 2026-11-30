-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagDense_proof_c0b0269bc7bc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:45:32.146975+00:00
-- url     : https://prove2.me/submissions/87c73374-4d58-414f-bdc1-108d5970efeb

import Mathlib
import Definitions.hex_23.hex_f2.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_HypLine
import Definitions.hex_dc.hex_2e.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_HypLineMore
import Definitions.hex_dc.hex_8c.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_HypLineBis
import Definitions.hex_aa.hex_22.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_HypLineAlt
import Definitions.hex_ba.hex_96.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_HypLineTer
import Definitions.hex_a9.hex_74.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_EventuallyInFrameDomain
import Definitions.hex_0b.hex_89.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_MCoordIdealGenericPointEq
import Definitions.hex_8f.hex_5f.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PTwinFlagDense
import Theorems.hex_ec.hex_52.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagDense_isValueAt_ne_zero_0c7ac6f83274
import Theorems.hex_fa.hex_d2.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagDense_isUnitAt_of_mem_chartRing_49665c8281a5
import Theorems.hex_9a.hex_f2.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagDense_exists_chart_a70a299ca1e3
import Theorems.hex_34.hex_ae.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagDense_isValueAt_coord_74bd7b8e0cfb
import Theorems.hex_2e.hex_93.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagDense_exists_isFrameOver_f907f02be2e7
import Theorems.hex_5b.hex_96.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagDense_exists_isValueAt_dualSec_612ee267c76f
import Theorems.hex_9b.hex_d9.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagDense_det_gvar_ne_zero_54df3de61027
import Theorems.hex_ea.hex_6f.Thm_P2M_GroundTheory_Heights__Heights_ArithVariety_exists_chart_5599c818fd08
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_92.hex_69.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_LowerBoundFree_IsValueAt_smul_91122206a473
import Theorems.hex_ff.hex_ad.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_ComponentDataEquivalence_mcPts_torus_bad3a02b4160
import Theorems.hex_44.hex_41.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagModelAlt_genPtR_inl_d73b63bd641a
import Theorems.hex_e9.hex_e3.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagModelAlt_genPtR_inr_78ac8ce6e15b
import Theorems.hex_7c.hex_15.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagModelAlt_stepTw_val_84e514208c45
import Theorems.hex_96.hex_b7.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_HermMetricEq_inFrameDomain_smul_f8681f2f9bcb
import Theorems.hex_96.hex_14.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_HermMetricEq_isValueAt_iff_ed4af8d9ca80
import Theorems.hex_d0.hex_5f.Thm_P2M_GroundTheory_Heights__Heights_exists_chart_3cad6f9af78e
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagModelAlt_genPtR_inl_d73b63bd641a
attribute [local simp] P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagModelAlt_genPtR_inr_78ac8ce6e15b
attribute [local simp] P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagModelAlt_stepTw_val_84e514208c45



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo FlagModelAlt
open GroundTheory.Heights₂.Heights.LowerBoundFree.FlagDense
namespace GroundTheory.Heights₂.Heights.LowerBoundFree.FlagDense
theorem _root_.solution (h₁ : FlagPolynomialValue.Statement) (h₂ : FlagGenericPointValue.Statement)
    (h₃ : FlagGenericPointScale.Statement) (h₄ : FlagGenericPoint.Statement) : FlagDense.Statement := by
  intro II Ψ _ _ K _ ι _ Ω _ _ E _ _ D Pl P h
  classical
  obtain ⟨z0, hz0, hgen⟩ := h₄ (mCoordIdeal D.y) _ D.arith
  obtain ⟨c, hyc, hzc⟩ := exists_chart hz0
  have hyk : ∀ k, D.y ⟨k, c k⟩ ≠ 0 := fun k => by
    have := hyc
    simp only [segreCoord] at this
    exact Finset.prod_ne_zero_iff.1 this k (Finset.mem_univ _)
  choose f b hfr using fun τ => exists_isFrameOver (D.W τ) c hyc
  have hfu : ∀ τ, IsUnitAt D.y (f τ) z0 := fun τ =>
    isUnitAt_of_mem_chartRing hgen hyc hzc (hfr τ).2.1 (hfr τ).2.2.1
  have hV : ∀ τ (i : Fin D.N) (m : Fin (P.M τ i)) (q : Fin ((i : ℕ) + 1) → Fin D.N),
      ∃ v, IsValueAt D.y (P.gen τ i m (b τ ∘ q) * IndefiniteRowSideFullHecke.LowerBoundFree.twistFactor D.y c P.b) z0 v :=
    fun τ i m q => exists_isValueAt_dualSec (P.global τ i m c hyc) (hfr τ) hz0 hzc (hfu τ) q
  choose VT hVT using hV
  refine ⟨b, fun τ => (hfr τ).2.2.2.1, fun F hF => ?_⟩

  have htw0 : IndefiniteRowSideFullHecke.LowerBoundFree.twistFactor D.y c P.b ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun k _ => zpow_ne_zero _ (hyk k)
  let α : K ⊕ (Ψ × Fin (D.N - 1)) → Ω :=
    Sum.elim (fun k => (D.y ⟨k, c k⟩)⁻¹) (fun _ => IndefiniteRowSideFullHecke.LowerBoundFree.twistFactor D.y c P.b)
  have hα : ∀ β, IsUnit (α β) := by
    rintro (k | q)
    · exact isUnit_iff_ne_zero.2 (inv_ne_zero (hyk k))
    · exact isUnit_iff_ne_zero.2 htw0
  have hF' := (h₃ Pl D.y (wedgeVals Pl b) α hα F).not.2 hF
  let x' : (Σ k, ι k) → ℂ := fun p => z0 p / z0 ⟨p.1, c p.1⟩
  let V' : WedgeVals Pl ℂ := fun q m cc => VT q.1 (stepTw q.2) (Fin.cast (h.M_eq q.1 q.2) m) cc
  have hx : ∀ p, IsValueAt D.y (α (Sum.inl p.1) * D.y p) z0 (x' p) := fun p =>
    isValueAt_coord (hyk p.1) (hzc p.1)
  have hVv : ∀ q m cc, IsValueAt D.y (α (Sum.inr q) * wedgeVals Pl b q m cc) z0 (V' q m cc) := by
    intro q m cc
    show IsValueAt D.y (IndefiniteRowSideFullHecke.LowerBoundFree.twistFactor D.y c P.b *
      Pl.gen q.1 q.2 m (exteriorPower.ιMulti Ω _ (b q.1 ∘ cc))) z0 _
    rw [h.gen_eq, mul_comm]
    exact hVT _ _ _ _
  have hval := h₁ D.y z0 _ _ (h₂ Pl z0 _ x' _ V' hx hVv) F

  have hQ0 : aeval (genPtR Pl x' V') F ≠ 0 := by
    obtain ⟨μ, hμ⟩ := MvPolynomial.ne_zero_iff.1 hF'
    intro h0
    exact isValueAt_ne_zero hgen (hval μ) hμ (by rw [h0, coeff_zero])

  obtain ⟨w, hw⟩ : ∃ w : GV D.toComponentData → ℂ, eval w (aeval (genPtR Pl x' V') F *
      (∏ β, X (Sum.inl β)) * ∏ τ, (Matrix.of fun a p =>
        (X (Sum.inr (τ, a, p)) : MvPolynomial (GV D.toComponentData) ℂ)).det) ≠ 0 := by
    by_contra hne
    push Not at hne
    refine mul_ne_zero (mul_ne_zero hQ0 (Finset.prod_ne_zero_iff.2 fun β _ => X_ne_zero _))
      (Finset.prod_ne_zero_iff.2 fun τ _ => det_gvar_ne_zero D.toComponentData τ)
      (MvPolynomial.funext fun x => by rw [hne x, map_zero])
  rw [map_mul, map_mul, map_prod, map_prod] at hw
  have hwQ := (mul_ne_zero_iff.1 (mul_ne_zero_iff.1 hw).1).1
  have hwT := (mul_ne_zero_iff.1 (mul_ne_zero_iff.1 hw).1).2
  have hwg := (mul_ne_zero_iff.1 hw).2
  have hwT' : ∀ β, w (Sum.inl β) ≠ 0 := fun β => by
    have := Finset.prod_ne_zero_iff.1 hwT β (Finset.mem_univ _)
    rwa [eval_X] at this
  have hwg' : ∀ τ, (Matrix.of fun a p => w (Sum.inr (τ, a, p))).det ≠ 0 := fun τ => by
    have := Finset.prod_ne_zero_iff.1 hwg τ (Finset.mem_univ _)
    rw [RingHom.map_det] at this
    convert this using 2
    ext a p
    simp

  let t : K → ℂ := fun k => w (Sum.inl (Sum.inl k)) / z0 ⟨k, c k⟩
  have ht : ∀ k, t k ≠ 0 := fun k => div_ne_zero (hwT' _) (hzc k)
  let z := torusSmul t z0
  have hzP : z ∈ mcPts (mCoordIdeal D.y) := ComponentDataEquivalence.mcPts_torus D.arith.2.1.2.1 hz0 ht
  have hzck : ∀ k, z ⟨k, c k⟩ ≠ 0 := fun k => mul_ne_zero (ht k) (hzc k)
  let Z : ℂ := ∏ k, z ⟨k, c k⟩ ^ P.b k
  have hZ : Z ≠ 0 := Finset.prod_ne_zero_iff.2 fun k _ => zpow_ne_zero _ (hzck k)
  let G : Ψ → Matrix (Fin D.N) (Fin D.N) ℂ := fun τ => Matrix.of fun p a => w (Sum.inr (τ, a, p))
  let lam : Ψ → Fin D.N → ℂ := fun τ i =>
    if hi : (i : ℕ) < D.N - 1 then w (Sum.inl (Sum.inr (τ, ⟨i, hi⟩))) / Z else 1
  let wv : ∀ q : Ψ × Fin D.N, Fin (P.M q.1 q.2) → ℂ := fun q m =>
    lam q.1 q.2 * ∑ qq : Fin ((q.2 : ℕ) + 1) → Fin D.N,
      (∏ a, IndefiniteRowSideFullHecke.LowerBoundFree.firstCols (G q.1) ((q.2 : ℕ) + 1) q.2.isLt (qq a) a) * (VT q.1 q.2 m qq * Z)
  refine ⟨IndefiniteRowSideFullHecke.LowerBoundFree.yJoin P z wv, ⟨hzP, fun τ => ⟨c, f τ, b τ, G τ, lam τ, hfr τ,
    HermMetricEq.inFrameDomain_smul t ht ⟨hzc, hfu τ⟩, ?_, ?_, fun i m =>
      ⟨_, ⟨fun qq => VT τ i m qq * Z, fun qq => ⟨hzck, VT τ i m qq,
        HermMetricEq.isValueAt_iff.2 ((HermMetricEq.isValueAt_iff.1 (hVT τ i m qq)).smul t ht), rfl⟩, rfl⟩,
        rfl⟩⟩⟩, ?_⟩
  · show (Matrix.transpose (Matrix.of fun a p => w (Sum.inr (τ, a, p)))).det ≠ 0
    rw [Matrix.det_transpose]
    exact hwg' τ
  · intro i
    simp only [lam]
    split_ifs
    · exact div_ne_zero (hwT' _) hZ
    · exact one_ne_zero

  suffices key : ((eval (IndefiniteRowSideFullHecke.LowerBoundFree.yJoin P z wv)).comp (map (Int.castRingHom ℂ))).comp
      (forget h).toRingHom = (eval w).comp (aeval (genPtR Pl x' V')).toRingHom by
    have := congrArg (fun φ => φ F) key
    simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at this
    rw [this]
    exact hwQ
  refine MvPolynomial.ringHom_ext (fun n => by simp) fun j => ?_
  rcases j with ⟨k | ⟨τ, i⟩, t'⟩
  · simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, forget,
      rename_X, map_X, eval_X, aeval_X]
    change z ⟨k, t'⟩ = eval w (X (Sum.inl (Sum.inl k)) * C (x' ⟨k, t'⟩))
    simp only [eval_mul, eval_X, eval_C, z, torusSmul, t, x']
    field_simp
  · simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, forget,
      rename_X, map_X, eval_X, aeval_X]
    change lam τ (stepTw i) * _ = eval w (X (Sum.inl (Sum.inr (τ, i))) *
      ∑ cc : Fin ((i : ℕ) + 1) → Fin D.N, (∏ a, X (Sum.inr (τ, headIdx (step_le i) a, cc a))) *
        C (V' (τ, i) t' cc))
    have hl : lam τ (stepTw i) = w (Sum.inl (Sum.inr (τ, i))) / Z := by
      simp only [lam]
      rw [dif_pos (show ((stepTw i : Fin D.N) : ℕ) < D.N - 1 from i.isLt)]
      rfl
    have e : ∀ a v : ℂ, w (Sum.inl (Sum.inr (τ, i))) / Z * (a * (v * Z)) =
        w (Sum.inl (Sum.inr (τ, i))) * (a * v) := fun a v => by field_simp
    simp only [eval_mul, eval_X, eval_C, eval_sum, eval_prod]
    rw [hl, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun qq _ => e _ _
end GroundTheory.Heights₂.Heights.LowerBoundFree.FlagDense
