-- Prove2me | solution 1 for GlobalTheory.FrameEquiv.frameConst_levelMove
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T05:25:53.787486+00:00
-- url     : https://prove2.me/submissions/f09c7860-30f3-412e-aff6-4ebe0c90c2c6

import Mathlib
import Definitions.hex_a7.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasWitness
import Definitions.hex_59.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPushFrame
import Definitions.hex_53.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CanThetaAnFib
import Definitions.hex_c5.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsApplyPvNeZero
import Definitions.hex_50.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsObjMapPhi
import Definitions.hex_84.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AnFibFrEqOfExLeftEq
import Definitions.hex_ca.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalMatrixIsRatOf
import Definitions.hex_eb.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvREqOfReadsSmul
import Definitions.hex_6c.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermFormReindex
import Definitions.hex_6e.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsLetterRowWeightDictionary
import Definitions.hex_ef.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_FramedPointGeneratorIsThetaLevelOne
import Definitions.hex_57.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HermitianFormAtFrameLaws
import Definitions.hex_35.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_CastFrMemDom
import Definitions.hex_b0.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelOneThetaEqSmulOfSelfDualLattice
import Definitions.hex_8d.hex_46.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_UniformisationComponentLatticesMarkings
import Definitions.hex_0b.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_UnitFrameEqOrthonormalMulTriangular
import Definitions.hex_5e.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ThetaMultiplierUnitary
import Definitions.hex_7e.hex_13.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_CmHostUnitAddConjEqOne
import Definitions.hex_22.hex_df.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_NegBaseElementImNegBaseEmbedding
import Definitions.hex_95.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HostHalfRootAddConjEqOne
import Theorems.hex_63.hex_4d.Thm_Formalism_L2_PjFree_isUnf_ofPj
import Theorems.hex_54.hex_b1.Thm_GlobalTheory_Dict_exists_dic
import Theorems.hex_a7.hex_c4.Thm_GlobalTheory_Dict_uw_lattice
import Theorems.hex_8d.hex_23.Thm_GlobalTheory_FrameEquiv_GenMove_eFrame_move
import Theorems.hex_ec.hex_49.Thm_GlobalTheory_FrameEquiv_GenMove_isRealPt_actO
import Theorems.hex_f3.hex_a0.Thm_GlobalTheory_FrameEquiv_GenMove_isUnitFr_of_archM
import Theorems.hex_18.hex_bc.Thm_GlobalTheory_FrameEquiv_GenMove_perFr_cast
import Theorems.hex_f6.hex_d7.Thm_GlobalTheory_FrameEquiv_GenMove_values_of_move
import Theorems.hex_62.hex_fc.Thm_GlobalTheory_FrameEquiv_LatMove_lattice_move
import Theorems.hex_5b.hex_36.Thm_GlobalTheory_FrameEquiv_canTheta_anFib
import Theorems.hex_c3.hex_e4.Thm_GlobalTheory_FrameEquiv_hasWitness_of_is
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Matrix MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.ThFr GlobalTheory.Dict GlobalTheory.FrameEquiv
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level Host
open GlobalTheory.SW hiding Level
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR.Datum Formalism.L2.Pj
open scoped TensorProduct ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
open GlobalTheory.FrameEquiv.GenMove GlobalTheory.IndefiniteRowSideFullHecke.ColumnDataLaws
theorem solution : ∀ (D : D7) (H : Geo.Tor.Host D.host.E) (Dw : Datum H) (l : Geo.Tor.Level H) (Xo : Moduli Dw l) (c : Coeff l) (σ : c.F →+* ℂ) (W : HSp D) (U : Unf Xo c σ W.rank) (dict : GA D W → Σ k, Frame (U.X k).Ψ W.rank) (ι : Dw.La →ₗ[𝓞 D.host.E] (Fin W.rank → D.host.E)) (x₀ : (D.host.E →+* ℂ) → Matrix (Fin W.rank) (Fin W.rank) ℂ), GeoSet W U dict x₀ → LatEmb W ι → ∀ (V : HSp D) (ψ : AddChar (AF D.host.F) ℂ) (θ : InfFam D) (om : GA D V × GA D W →* Module.End ℂ (WO V W → ℂ)) (s : D.what₂.Tau → Matrix (Fin W.rank) (Fin W.rank) ℂ) (L : Lt D.host.E W.rank) (f₀ : WO V W → ℂ) (mu : GA D W → ℂ), AdSet V W ψ θ om s L f₀ mu → ∀ cc : U.Comp → ℂ, GlobalTheory.IndefiniteRowSideFullHecke.ColumnDataLaws.IsFrameConst W rfl dict ι x₀ ψ V om f₀ mu cc → ∀ (κ : GA D W) (lev levA : Dw.La →ₗ[𝓞 D.host.E] Dw.La), GlobalTheory.IndefiniteRowSideFullHecke.GeneralDiagonalMatrix.StabLat W κ → GlobalTheory.IndefiniteRowSideFullHecke.GeneralDiagonalMatrix.LevAgrees W ι l.M (Mfr l) κ lev → ∀ (h : GA D W) (hx : (dict h).2 ∈ (U.X (dict h).1).dom) (y' : FrPt Xo c (CAt σ)), levR (lev, levA) (U.un (dict h).1 ⟨(dict h).2, hx⟩) y' → ∀ (a : (D.host.E →+* ℂ) × ℕ → ℕ), ∀ f ∈ sec Xo c a V.rank, cc (dict h).1 * toC (evR Xo c f y') = cc (dict (h * κ)).1 * rdU U f (dict (h * κ)).1 (dict (h * κ)).2 := by
  intro D H Dw l Xo c σ W U dict ι x₀ hG hι V ψ θ om s L f₀ mu hAd cc hcc κ lev levA hκ hlev h hx y' hy' a f hf
  obtain ⟨⟨d, hd⟩, hall⟩ := hcc
  obtain ⟨_, ⟨γ, hγ⟩, hA⟩ := hall d hd h
  obtain ⟨hx₂, ⟨γ', hγ'⟩, hA'⟩ := hall d hd (h * κ)
  obtain ⟨⟨Pm, hPm⟩, hB⟩ := hA γ hγ
  obtain ⟨⟨Pm', hPm'⟩, hB'⟩ := hA' γ' hγ'
  obtain ⟨⟨⟨Hm, ϑ⟩, hp⟩, hC⟩ := hB Pm hPm
  obtain ⟨⟨⟨Hm', ϑ'⟩, hp'⟩, hC'⟩ := hB' Pm' hPm'
  replace hC := hC _ hp
  replace hC' := hC' _ hp'
  clear hA hA' hB hB' hall
  obtain ⟨ga, hs, hrat, hun, e1, e2, hcong⟩ :=
    GlobalTheory.FrameEquiv.LatMove.lattice_move D H Dw l Xo c σ W U dict ι x₀ hG hι d hd κ lev hκ hlev h γ γ' hγ hγ'
  obtain ⟨hσ, hU, h1, hA1, hmod, -, -, -, hor, -⟩ := hG
  obtain ⟨-, -, hom, -, -, ⟨hψ, hvac⟩, hmul, hnorm, -, hstab, -⟩ := hAd
  have hu := isUnitFr_of_archM W _ (hmod _) (hor _) (hd.1 _) _ _ hγ.2
  have hu' := isUnitFr_of_archM W _ (hmod _) (hor _) (hd.1 _) _ _ hγ'.2
  obtain ⟨Wt, hWt⟩ := GlobalTheory.FrameEquiv.hasWitness_of_is D H Dw l Xo c σ _ U hσ hU h1 W rfl dict ι x₀ d hd
  obtain ⟨g, e, F, ik, φ, th⟩ := d
  cases hWt
  have hU' := (Formalism.L2.PjFree.isUnf_ofPj U).2 hU
  have key : ∀ k : U.Comp, SelfD (U.X k) (U.X k).Λ ∧ IsMark l (U.X k).Λ (Wt.mark k) ∧
      ∃ (bas : (Fin Wt.g ⊕ Fin Wt.g → ℤ) ≃ₗ[ℤ] (U.X k).Λ) (idx : Fin Wt.g ≃ (U.X k).Ψ × Fin W.rank),
      IsSympl (U.X k) bas ∧
      (∀ x v j, pv (U.X k) idx x v j = perFr (U.X k) x v (relab c σ (Wt.e j).1) (Wt.e j).2) ∧
      (∀ j, rowType (U.X k) (idx j) = relab c σ (Wt.e j).1) := fun k => by
    obtain ⟨-, hsd, hmk, -⟩ := uw_lattice _ H Dw l Xo c σ _ _ hσ hU' h1 Wt k
    obtain ⟨Dc, hDc, -⟩ := exists_dic _ H Dw l c σ _ Wt.g 0 (U.X k) 0 Wt.e hσ hU.1 (hU.2.1 k).1 (hU.2.1 k).2 hsd
      ⟨fun _ => antitone_const, Even.zero⟩
    have hper := Dc.per_eq
    have hty := Dc.ty_eq
    rw [hDc] at hper hty
    exact ⟨hsd, hmk, Dc.bas, Dc.idx, Dc.sympl, hper, hty⟩
  obtain ⟨hsd, -, bas, idx, hsy, hper, hty⟩ := key (dict h).1
  obtain ⟨-, hmk', bas', idx', hsy', hper', hty'⟩ := key (dict (h * κ)).1
  let _ : Algebra c.F ℂ := σ.toAlgebra
  obtain ⟨A, hM, hR, hm1, hH⟩ := (GlobalTheory.FrameEquiv.canTheta_anFib _ H Dw l Xo c σ _ _ hσ hU' h1 Wt (dict h).1 bas idx hsy hper hty
    ⟨_, hx⟩ hu Pm (fun a j => congrFun (hPm a) j)).2 Hm ϑ hp
  obtain ⟨A₂, hM₂, hR₂, -, hH₂⟩ := (GlobalTheory.FrameEquiv.canTheta_anFib _ H Dw l Xo c σ _ _ hσ hU' h1 Wt (dict (h * κ)).1 bas' idx' hsy'
    hper' hty' ⟨_, hx₂⟩ hu' Pm' (fun a j => congrFun (hPm' a) j)).2 Hm' ϑ' hp'
  obtain ⟨t, ht, ⟨v, hv⟩, hpv, hhx, hval⟩ := values_of_move (y' := y') hs A A₂ ga hsy hsy' hx hsd hun
    (fun v => funext fun j => (hper _ v j).trans ((perFr_cast hs _ _ _ _).trans (hper' _ v j).symm))
    (fun j => (hty j).trans (hty' j).symm) hA1 e1 e2 hy' hmk' hM hM₂ hcong hR hR₂ hm1
  have hf₂ : rdU U f (dict (h * κ)).1 (dict (h * κ)).2 = t ^ V.rank * toC (evR Xo c f y') :=
    (dif_pos hx₂).trans (hval a V.rank f hf)
  obtain ⟨⟨w, hw⟩, hE⟩ := hC (Matrix.of fun i _ => v i)
  have hE1 := hE w hw
  have hE2 := (hC' _).2 _ (isRealPt_actO V W hrat hw)
  have hz : ∀ u, DictDat.coord W dict ⟨Wt.g, Wt.e, Wt.F, Wt.ik, Wt.φ, th⟩ h u = pv _ idx (dict h).2 u :=
    fun u => funext fun j => (hper _ u j).symm
  have hz' : ∀ u, DictDat.coord W dict ⟨Wt.g, Wt.e, Wt.F, Wt.ik, Wt.φ, th⟩ (h * κ) u =
      pv _ idx' (dict (h * κ)).2 u := fun u => funext fun j => (hper' _ u j).symm
  have hcol : ∀ b : Fin V.rank, (fun i => ((ga : Matrix (Fin W.rank) (Fin W.rank) D.host.E) *
      (Matrix.of fun i _ => v i : Matrix (Fin W.rank) (Fin V.rank) D.host.E)) (Fin.cast rfl i) b) =
      (ga : Matrix (Fin W.rank) (Fin W.rank) D.host.E) *ᵥ v := fun b => rfl
  have hcol0 : ∀ b : Fin V.rank, (fun i =>
      (Matrix.of fun i _ => v i : Matrix (Fin W.rank) (Fin V.rank) D.host.E) (Fin.cast rfl i) b) = v := fun b => rfl
  have hmove := eFrame_move hψ hom hvac.theta (mul_mem hγ'.1.1 (inv_mem hγ.1.1)) (hstab κ hκ) (γ * h) w
  have eg : γ' * γ⁻¹ * (γ * h) * κ = γ' * (h * κ) := by group
  rw [eg] at hmove
  have hHH : ∀ z z', hermForm Hm' z z' = hermForm Hm z z' :=
    fun z z' => (hH₂ z z').trans ((hhx z z').trans (hH z z').symm)
  replace hpv : ∀ u, pv (U.X (dict (h * κ)).1) idx' (dict (h * κ)).2
      ((ga : Matrix (Fin W.rank) (Fin W.rank) D.host.E) *ᵥ u) = pv (U.X (dict h).1) idx (dict h).2 u := hpv
  replace hv : ϑ (pv (U.X (dict h).1) idx (dict h).2 v) ≠ 0 := hv
  simp only [hz, hz', hcol, hcol0, hpv, hHH, hmove, hmul, ht, Pi.smul_apply, smul_eq_mul, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, mul_pow] at hE1 hE2
  have n1 : mu h ≠ 0 := norm_ne_zero_iff.1 (by rw [hnorm]; exact one_ne_zero)
  have n2 : mu κ ≠ 0 := norm_ne_zero_iff.1 (by rw [hnorm]; exact one_ne_zero)
  have hc : cc (dict h).1 = cc (dict (h * κ)).1 * t ^ V.rank := by
    apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero n1 n2) (pow_ne_zero V.rank hv))
    linear_combination hE2 - mu κ * hE1
  rw [hf₂, hc, mul_assoc]
