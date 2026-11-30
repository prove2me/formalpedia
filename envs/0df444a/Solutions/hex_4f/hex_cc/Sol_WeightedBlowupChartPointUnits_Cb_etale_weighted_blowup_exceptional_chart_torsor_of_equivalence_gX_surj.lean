-- Prove2me | solution 1 for WeightedBlowupChartPointUnits.Cb.etale_weighted_blowup_exceptional_chart_torsor_of_equivalence.gX_surj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T20:15:10.020393+00:00
-- url     : https://prove2.me/submissions/934b553f-4bf8-4415-974e-bae7ff45010f

import Mathlib
import Definitions.hex_2a.hex_fb.Def_Development_EtaleCohomology_CohomologicalPurity_LeafWEqvLPf
import Definitions.hex_56.hex_53.Def_Development_EtaleCohomology_CohomologicalPurity_LeafWCechRec
import Definitions.hex_15.hex_86.Def_Development_EtaleCohomology_KummerExtensions_EtaleWeightedBlowupExceptionalChartTorsorOfEquiv
import Theorems.hex_9f.hex_b2.Thm_WeightedBlowupChartPointUnits_Cb_etale_weighted_blowup_exceptional_chart_torsor_of_equivalence_ptOf_ringOf
import Theorems.hex_fa.hex_69.Thm_P2M_WeightedBlowupChartPointUnits_Cb_etale_weighted_blowup_exceptional_chart_torsor_of_equivalence_rX___fe08a0f5e060
import Theorems.hex_3e.hex_26.Thm_WeightedBlowupChartPointUnits_Cb_etale_weighted_blowup_exceptional_chart_torsor_of_equivalence_ringOf_specMap
import Theorems.hex_e8.hex_e4.Thm_WeightedBlowupChartPointUnits_Cb_etale_weighted_blowup_exceptional_chart_torsor_of_equivalence_prod_ext
import Theorems.hex_80.hex_89.Thm_WeightedBlowupChartPointUnits_Cb_etale_weighted_blowup_exceptional_chart_torsor_of_equivalence_prod_mk
import Theorems.hex_d1.hex_5c.Thm_WeightedBlowupChartPointUnits_Cb_etale_weighted_blowup_exceptional_chart_torsor_of_equivalence_pb_mk
import Theorems.hex_1a.hex_c6.Thm_WeightedBlowupChartPointUnits_Cb_etale_weighted_blowup_exceptional_chart_torsor_of_equivalence_weighted_vector_of_unit_leading_unit_eq
import Theorems.hex_10.hex_9a.Thm_WeightedBlowupChartPointUnits_Cb_etale_weighted_blowup_exceptional_chart_torsor_of_equivalence_ratio_wv
import Theorems.hex_80.hex_03.Thm_WeightedBlowupChartPointUnits_Cb_etale_weighted_blowup_exceptional_chart_torsor_of_equivalence_ptOf_unitOf
import Theorems.hex_d1.hex_13.Thm_WeightedBlowupChartPointUnits_Cb_etale_weighted_blowup_exceptional_chart_torsor_of_equivalence_rX_vtx
import Theorems.hex_c0.hex_92.Thm_WeightedBlowupChartPointUnits_Cb_etale_weighted_blowup_exceptional_chart_torsor_of_equivalence_tPt_vtx
import Theorems.hex_ef.hex_3d.Thm_WeightedBlowupChartPointUnits_Cb_etale_weighted_blowup_exceptional_chart_torsor_of_equivalence_wb_fst
import Theorems.hex_c3.hex_b5.Thm_WeightedBlowupChartPointUnits_Cb_etale_weighted_blowup_exceptional_chart_torsor_of_equivalence_wb_snd
import Theorems.hex_4a.hex_39.Thm_WeightedBlowupChartPointUnits_Cb_etale_weighted_blowup_exceptional_chart_torsor_of_equivalence_prh_fst
import Theorems.hex_e0.hex_e2.Thm_WeightedBlowupChartPointUnits_Cb_etale_weighted_blowup_exceptional_chart_torsor_of_equivalence_prh_snd
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_b4.hex_fc.Thm_LateralTheory_CohomologicalPurity_Thom_hom_ext
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Thom LateralTheory.CohomologicalPurity.Thom.ExcP.Chart
open WeightedBlowupChartPointUnits WeightedBlowupChartPointUnits.Cb WeightedBlowupChartPointUnits.Cb.etale_weighted_blowup_exceptional_chart_torsor_of_equivalence
variable {d : ℕ} {R : Type} [CommRing R]
namespace WeightedBlowupChartPointUnits.Cb.etale_weighted_blowup_exceptional_chart_torsor_of_equivalence
theorem _root_.solution (I : Ideal (MvPolynomial (Fin d) R)) (hI : Ideal.span (Set.range MvPolynomial.X) = I)
    (n : ℕ) (T : Scheme.{0}ᵒᵖ) (y : Fin (n + 1) → (yoneda.obj (Uo d R I ⨯ Gm)).obj T)
    (z : (yoneda.obj (Uo d R I)).obj T) (hy : ∀ i, (yoneda.map (gmU d R I)).app T (y i) = z) :
    ∃ x : ((Xs d R).obj (op (SimplexCategory.mk n))).obj T,
      ∀ i, (gX I hI).app T (((Xs d R).map (vtx n i).op).app T x) = y i := by
  let V : Scheme.{0} := T.unop
  let h : V ⟶ Spec (CommRingCat.of (MvPolynomial (Fin d) R)) := (show V ⟶ Uo d R I from z) ≫ (off _ I).ι
  let E := ringOf h
  let s : V ⟶ Spec (CommRingCat.of R) :=
    h ≫ Spec.map (CommRingCat.ofHom (MvPolynomial.C : R →+* MvPolynomial (Fin d) R))
  let xs : Fin d → Γ(V, ⊤) := fun k => E (MvPolynomial.X k)
  let τ : Fin (n + 1) → (Γ(V, ⊤))ˣ := fun i => unitOf ((show V ⟶ Uo d R I ⨯ Gm from y i) ≫ prod.snd)
  let c : ComposableArrows (WVec d V) n := chainW τ xs
  have hE : ringA s ((c.obj 0)) = E := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [ringA, s, ringOf_specMap, E]
    · intro k
      have : ratio (c.obj 0) = xs := ratio_wv _ _
      simp [ringA, this, xs]
  have htail : ∀ i (p : V), ∃ j : Fin (d + 1), 1 ≤ j.val ∧ p ∈ V.basicOpen ((c.obj i).1.1 j) := by
    intro i p
    have hp : h p ∈ off (MvPolynomial (Fin d) R) I := by
      have e : h p = (off (MvPolynomial (Fin d) R) I).ι ((show V ⟶ Uo d R I from z) p) := rfl
      rw [e]
      have := Set.mem_range_self (f := (off (MvPolynomial (Fin d) R) I).ι) ((show V ⟶ Uo d R I from z) p)
      rwa [Scheme.Opens.range_ι] at this
    obtain ⟨k, hk⟩ := (mem_off h p MvPolynomial.X I hI).1 hp
    refine ⟨k.succ, by simp, ?_⟩
    change p ∈ V.basicOpen ((Fin.cons (τ i : Γ(V, ⊤)) (fun k => (τ i : Γ(V, ⊤)) * xs k) : Fin (d + 1) → Γ(V, ⊤)) k.succ)
    rw [Fin.cons_succ, Scheme.basicOpen_mul, Scheme.basicOpen_of_isUnit _ (τ i).isUnit]
    exact ⟨trivial, hk⟩
  let c1 : ComposableArrows (Vec (d + 1) 1 V) n := chainL c htail
  obtain ⟨a, ha1, ha2⟩ := prod_mk (A := Wsp d) (B := sp R) (n := op (SimplexCategory.mk n)) (T := T) c s
  obtain ⟨b, hb1, hb2⟩ := prod_mk (A := Pj (d + 1) 1) (B := sp R) (n := op (SimplexCategory.mk n)) (T := T) c1 s
  have hca : chn a = c := ha1
  have hsa : bas a = s := ha2
  have hcond : ((wb d R).app (op (SimplexCategory.mk n))).app T a =
      ((pr d R).hom.app (op (SimplexCategory.mk n))).app T b := by
    apply prod_ext
    · rw [wb_fst, prh_fst, hca, hb1]; rfl
    · rw [wb_snd, prh_snd, hsa, hb2]
  obtain ⟨x, hx1, -⟩ := pb_mk (wb d R) (pr d R).hom a b hcond
  have hxa : xa x = a := hx1
  refine ⟨x, fun i => ?_⟩
  change (prod.lift (evS (rX I hI) _ T (((Xs d R).map (vtx n i).op).app T x))
    (tPt (xa (((Xs d R).map (vtx n i).op).app T x))) : V ⟶ Uo d R I ⨯ Gm) = y i
  apply prod.hom_ext
  · rw [prod.lift_fst, rX_vtx]
    have hz : (show V ⟶ Uo d R I ⨯ Gm from y i) ≫ prod.fst = z := hy i
    rw [hz]
    refine (cancel_mono (off (MvPolynomial (Fin d) R) I).ι).1 ?_
    rw [rX_ι, hxa, ptW, hsa, hca, hE]
    exact ptOf_ringOf h
  · rw [prod.lift_snd, tPt_vtx, hxa, hca]
    have : unit0 (c.obj i) = τ i := weighted_vector_of_unit_leading_unit_eq _ _
    rw [this]
    exact ptOf_unitOf _
end WeightedBlowupChartPointUnits.Cb.etale_weighted_blowup_exceptional_chart_torsor_of_equivalence
