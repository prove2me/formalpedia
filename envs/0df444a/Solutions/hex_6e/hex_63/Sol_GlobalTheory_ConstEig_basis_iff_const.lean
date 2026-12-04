-- Prove2me | solution 1 for GlobalTheory.ConstEig.basis_iff_const
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T23:01:40.265467+00:00
-- url     : https://prove2.me/submissions/66a6e86e-18ec-45a3-81e6-6c9ac2654ce4

import Mathlib
import Definitions.hex_b4.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFramedPointChangedByLetters
import Definitions.hex_75.hex_43.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_ArcFramePointTruncation
import Definitions.hex_24.hex_48.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsConstantLieBasisArcGroup
import Definitions.hex_82.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ConstantArcEigenbasisFlatBaseChange
import Definitions.hex_c8.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ArcWitnessTangentFamily
import Theorems.hex_b4.hex_2c.Thm_GlobalTheory_ConstEig_eig_toPowerSeries
import Theorems.hex_55.hex_04.Thm_GlobalTheory_BasisUniv_comb_iff
import Theorems.hex_03.hex_bd.Thm_GlobalTheory_BasisUniv_eig_iff
import Theorems.hex_79.hex_40.Thm_GlobalTheory_BasisUniv_isTangent_of_comb
import Theorems.hex_93.hex_4d.Thm_GlobalTheory_ConstLie_eq_of_red
import Theorems.hex_a3.hex_9b.Thm_GlobalTheory_ConstLie_exists_const_basis
import Theorems.hex_c7.hex_09.Thm_GlobalTheory_ConstLie_exists_gtComb
import Theorems.hex_a4.hex_30.Thm_GlobalTheory_ConstLie_red_eq_of_comb
import Theorems.hex_82.hex_c7.Thm_GlobalTheory_ConstTan_fst_dualMapR
import Theorems.hex_cc.hex_d6.Thm_GlobalTheory_ConstTan_fst_jet
import Theorems.hex_65.hex_c6.Thm_GlobalTheory_ConstTan_snd_dualMapR
import Theorems.hex_a2.hex_36.Thm_GlobalTheory_ConstTan_snd_jet
import Theorems.hex_62.hex_b0.Thm_GlobalTheory_Conv_coe_expandConv
import Theorems.hex_8f.hex_6f.Thm_GlobalTheory_Conv_coe_expandConvLaurent
import Theorems.hex_23.hex_c0.Thm_GlobalTheory_Conv_evLoc_algebraMap
import Theorems.hex_0f.hex_09.Thm_GlobalTheory_Conv_expandConv_u
import Theorems.hex_df.hex_c6.Thm_GlobalTheory_EigFlat_eig_iff
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_41.hex_dd.Thm_GlobalTheory_T_exists_unique_constant_tangent_vectors_along_arc
import Theorems.hex_d7.hex_7e.Thm_GlobalTheory_T_lieImg_iff_isLieComb_of_gtComb
import Theorems.hex_8f.hex_7e.Thm_GlobalTheory_TorusExt_qkMk_g
import Theorems.hex_c7.hex_2c.Thm_GlobalTheory_TorusExt_qkMk_y
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_e3.hex_5c.Thm_ReciprocityTheory_ChartRestriction_G_Chart_univChartLoc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.ConstTan.fst_dualMapR
attribute [local simp] GlobalTheory.ConstTan.fst_jet
attribute [local simp] GlobalTheory.ConstTan.snd_dualMapR
attribute [local simp] GlobalTheory.ConstTan.snd_jet
attribute [local simp] GlobalTheory.Conv.coe_expandConv
attribute [local simp] GlobalTheory.Conv.coe_expandConvLaurent
attribute [local simp] GlobalTheory.Conv.evLoc_algebraMap
attribute [local simp] GlobalTheory.Conv.expandConv_u
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.TorusExt.qkMk_g
attribute [local simp] GlobalTheory.TorusExt.qkMk_y
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField CartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.ArcQ
open Matrix GlobalTheory.BasisUniv GlobalTheory.ConstLie
namespace GlobalTheory.ConstEig
theorem _root_.solution : Out.GlobalFnsSt → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) (O : Type) [CommRing O] (β : O →+* c.F) (Y : Model Xo c β) (A : Type) [CommRing A] [IsDomain A] [IsLocalRing A] [IsNoetherianRing A] (b : O →+* A) (a : ArcIn Dw l β A b) (χ : Sp (PowerSeries A) ⟶ Y.X) (W : Wit Y a χ) (t : 𝓞 E →+* A) (m : ℕ) (e : Fin m → Out.GtPt a.D₀ (epsR A)) (v : Fin m → (epsR (PowerSeries A) ⟶ W.t.G)) (eig : (epsR (PowerSeries A) ⟶ W.t.G) → Prop), (∀ w, eig w ↔ ∀ x : 𝓞 E, (w ≫ W.t.act.act x).left = spMap (epsScaleR (PowerSeries.C (R := A) (t x))) ≫ w.left) → (∀ k, LieImg W (e k) (v k)) → (∀ k, IsTangent (v k) ∧ eig (v k)) → ((∀ w, IsTangent w → eig w → ∃! cf : Fin m → PowerSeries A, IsLieComb cf v w) ↔ ∀ ν w, LieImg W ν w → IsTangent w → eig w → ∃! cf : Fin m → A, GtComb cf e ν) := by
  intro hG E _ _ _ H Dw l Xo c O _ β Y A _ _ _ _ b a χ W t m e v eig heig hev hv
  have ex := GlobalTheory.T.exists_unique_constant_tangent_vectors_along_arc hG E H Dw l Xo c O β Y A b a χ W
  have lin := GlobalTheory.T.lieImg_iff_isLieComb_of_gtComb hG E H Dw l Xo c O β Y A b a χ W

  have back : ∀ {n : ℕ} {e₀ : Fin n → Out.GtPt a.D₀ (epsR A)} {v₀ : Fin n → (epsR (PowerSeries A) ⟶ W.t.G)},
      (∀ k, LieImg W (e₀ k) (v₀ k)) → ∀ {ν w} {cf : Fin n → PowerSeries A}, LieImg W ν w → IsLieComb cf v₀ w →
      GtComb (fun i => PowerSeries.constantCoeff (cf i)) e₀ ν := fun {n e₀ v₀} h₀ ν w cf hw hc => by
    obtain ⟨ν', hν'⟩ := exists_gtComb (fun i => PowerSeries.constantCoeff (cf i)) e₀
    obtain ⟨t', ht', -⟩ := (ex ν').1
    obtain rfl : ν = ν' := eq_of_red W hG hw ht'
      (red_eq_of_comb _ hc ((lin n _ e₀ ν' v₀ t' h₀ hν').1 ht') (fun i => by simp) fun _ => rfl)
    exact hν'
  constructor
  · intro h ν w hw ht he
    obtain ⟨cf, hc, hu⟩ := h w ht he
    refine ⟨_, back hev hw hc, fun cf' h' => funext fun i => ?_⟩
    rw [← hu _ ((lin m _ e ν v w hev h').1 hw)]
    simp
  · intro h w ht he
    obtain ⟨g, e₁, v₁, M, hev₁, hv₁, hcomb, hM⟩ := exists_const_basis hG E H Dw l Xo c O β Y A b a χ W
    have hsm : Smooth W.t.G.hom := W.t.semi.smooth
    have hmon : ∀ x, IsMonHom (W.t.act.act x) := W.t.act.hom
    obtain ⟨n, y, hy⟩ := Chart.univChartLoc W.t.G
    have hU : ∀ k, ∃ U : Fin g → A, IsLieComb (fun j => PowerSeries.C (R := A) (U j)) v₁ (v k) := fun k => by
      obtain ⟨U, hU, -⟩ := hcomb _ (((ex (e k)).2 _ (hev k)).2 (hv k).1)
      exact ⟨U, (lin g U e₁ (e k) v₁ _ (fun i => (hev₁ i).2) hU).1 (hev k)⟩
    choose U hU using hU
    have hMR : ∀ x i, IsLieComb ((M x).map (PowerSeries.C (R := A)) i) v₁ (v₁ i ≫ W.t.act.act x) := hM
    obtain ⟨z, hz, -⟩ := hv₁.2 w ht
    simp only [comb_iff hy hv₁ hU hz]
    refine GlobalTheory.ConstEig.eig_toPowerSeries M (fun x => t x) U (fun s hs => ?_) z
      (fun x => (eig_iff hy hv₁ _ (hMR x) hz _).1 ((heig w).1 he x))
    obtain ⟨ν, hν⟩ := exists_gtComb s e₁
    obtain ⟨w', hw', -⟩ := (ex ν).1
    have hc := (lin g s e₁ ν v₁ w' (fun i => (hev₁ i).2) hν).1 hw'
    have key : ∀ cf : Fin m → A, GtComb cf e ν ↔ s = ∑ k, cf k • U k := fun cf => by
      have e₂ : IsLieComb (fun k => PowerSeries.C (R := A) (cf k)) v w' ↔ s = ∑ k, cf k • U k := by
        rw [comb_iff hy hv₁ hU hc]
        constructor
        · intro q
          funext j
          have := congrArg (PowerSeries.constantCoeff (R := A)) (congrFun q j)
          simpa [Finset.sum_apply] using this
        · intro q
          funext j
          have := congrArg (PowerSeries.C (R := A)) (congrFun q j)
          simpa [Finset.sum_apply] using this
      rw [← e₂]
      exact ⟨fun q => (lin m cf e ν v w' hev q).1 hw', fun q => by simpa using back hev hw' q⟩
    have := h ν w' hw' (isTangent_of_comb hy hv₁.1 hc) ((heig w').2 fun x =>
      (eig_iff hy hv₁ _ (hMR x) hc _).2 (by
        funext j
        have := congrArg (PowerSeries.C (R := A)) (congrFun (hs x) j)
        simpa [Matrix.vecMul, dotProduct] using this))
    simpa only [key] using this
end GlobalTheory.ConstEig
