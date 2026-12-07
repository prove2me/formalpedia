-- Prove2me | solution 1 for GlobalTheory.AdjVecLocal.thetaVecLocal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T00:18:09.561849+00:00
-- url     : https://prove2.me/submissions/3b381b99-3205-4d62-baa8-8c569a9169ed

import Mathlib
import Definitions.hex_a2.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RestrictedTensorBasePointNormSq
import Definitions.hex_ae.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIntOv
import Definitions.hex_55.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNonvanishingFiniteDatumDefiniteLift
import Definitions.hex_d7.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdempotentMulEqZeroOfOrthogonal
import Definitions.hex_79.hex_94.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitProjAdeleComponentChartProperties
import Definitions.hex_d8.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitIdempotentPrimeProjectionCorrespondence
import Definitions.hex_7a.hex_36.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DegreeOnePrimeReductionSplitPlaceDictionary
import Definitions.hex_63.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitIdempotentBaseFunctionIdentityStatement
import Definitions.hex_1a.hex_da.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaFunctionSplitProductDatumIsPureTensorStatement
import Definitions.hex_e5.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DefiniteThetaLiftLocalVector
import Theorems.hex_3d.hex_57.Thm_GlobalTheory_AdjVecLocal_omegaK_eq
import Theorems.hex_1e.hex_0b.Thm_GlobalTheory_AdjVecLocal_omegaQ_eq
import Theorems.hex_00.hex_ed.Thm_GlobalTheory_AdjVecLocal_onHalfAdj_princ
import Theorems.hex_64.hex_cc.Thm_GlobalTheory_AdjVecLocal_onHalfAdj_top
import Theorems.hex_be.hex_f3.Thm_GlobalTheory_AdjVecLocal_isSBHalf_redFun
import Theorems.hex_7f.hex_5e.Thm_GlobalTheory_AdjVecLocal_prod_redFun
import Theorems.hex_9c.hex_06.Thm_GlobalTheory_AdjVecLocal_isSplitIdem_cA
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_09.hex_b1.Thm_Formalism_L2_Theta_cA_cA
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_a2.hex_9c.Thm_GlobalTheory_DualPairCheck_cA_cA
import Theorems.hex_d4.hex_9e.Thm_GlobalTheory_IndefiniteRowSideFullHecke_SymplecticTensorMeasures_cA_cA
import Theorems.hex_92.hex_9d.Thm_GlobalTheory_IsLatticeEmb_extend_apply
import Theorems.hex_ec.hex_2a.Thm_GlobalTheory_LatVac_cA_cA
import Theorems.hex_79.hex_52.Thm_GlobalTheory_PlaceDatum_cross_eq_zero
import Theorems.hex_16.hex_40.Thm_GlobalTheory_PlaceDatum_exists_isThetaAt
import Theorems.hex_9d.hex_54.Thm_GlobalTheory_PlaceDatum_idempotent_eq_of_orthogonal_decomp
import Theorems.hex_aa.hex_8c.Thm_GlobalTheory_PlaceDatum_isUnit_natCast
import Theorems.hex_91.hex_5f.Thm_GlobalTheory_PlaceModelSum_IsOrthSum_idem
import Theorems.hex_fb.hex_f7.Thm_GlobalTheory_PlaceModelSum_isSplitIdem_cA
import Theorems.hex_67.hex_33.Thm_GlobalTheory_PlaceRed_red_dict
import Theorems.hex_92.hex_e6.Thm_GlobalTheory_PlaceTensor_base_std
import Theorems.hex_0f.hex_14.Thm_GlobalTheory_PlaceVec_exists_isThetaAt
import Theorems.hex_40.hex_d7.Thm_GlobalTheory_PlaceVec_isIdemAt_inj
import Theorems.hex_6d.hex_9f.Thm_GlobalTheory_RootExch_cA_cA
import Theorems.hex_f7.hex_c2.Thm_GlobalTheory_SplitIdemDict_idem_dictionary
import Theorems.hex_4a.hex_ba.Thm_GlobalTheory_SplitScalar_infPart_splitIdem
import Theorems.hex_30.hex_63.Thm_GlobalTheory_T_split_idempotent_base_function_identity
import Theorems.hex_a1.hex_76.Thm_GlobalTheory_T_thetaFunction_splitProductDatum_isPureTensor
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_80.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimC_key
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.IsLatticeEmb.extend_apply



set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.IndefiniteRowSideFullHecke.RestrictedTensorSplitting GlobalTheory.PlaceTensor
open scoped TensorProduct ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
open GlobalTheory GlobalTheory.AdjVecLocal
variable {D : D7}
namespace GlobalTheory.AdjVecLocal
theorem _root_.solution : ∀ D : D7, ThetaVecLocal D := by
  intro D ψ θ S T sS sT ΛS ΛT βS βT Pg Q ξ f₀ f μ 𝓕 t ht hB hμ _ _ hdis hv
  classical
  obtain ⟨-, e, ⟨⟨es, hes, rfl⟩, hc⟩, hf⟩ := hv
  obtain ⟨d1, d2⟩ := GlobalTheory.SplitIdemDict.idem_dictionary D
  have hS := hB.2.2.1
  have hT := hB.2.2.2.1
  let ω : ∀ PP : Formalism.L2.DIV.Pl D.host.E, Matrix (Fin S.rank) (Fin T.rank) (Formalism.L2.DIV.kP PP) → ℂ :=
    fun PP => if PP ∈ Pg then locK else locQ (ξ PP)
  have ω1 : ∀ PP ∈ Pg, ω PP = locK := fun PP h => if_pos h
  have ω2 : ∀ PP ∈ Q, ω PP = locQ (ξ PP) := fun PP h => if_neg fun h' => Finset.disjoint_left.1 hdis h' h
  let v : Formalism.L2.DIV.Pl D.host.E → FinPl D := fun PP => PP.under (𝓞 D.host.F)
  have hvφ : ∀ {w : FinPl D} {φ : SplitProj D w} {PP}, IsProjAt φ PP → w = v PP := fun h =>
    HeightOneSpectrum.ext (d2 _ _ _ h).1.symm
  have hφ : ∀ PP ∈ Pg ∪ Q, ∃ φ : SplitProj D (v PP), IsIdemOf φ (es PP) ∧ IsProjAt φ PP := fun PP h => by
    obtain ⟨w, φ, h1, h2⟩ := d1 _ _ (hes PP h)
    obtain rfl := hvφ h2
    exact ⟨φ, h1, h2⟩
  have hsum : ∀ PP ∈ Pg ∪ Q, es PP + cA D (es PP) = idem D (.inl (v PP)) := fun PP h => (hφ PP h).choose_spec.1.2.1
  have ha : ∀ PP ∈ Pg ∪ Q, IsSplitIdem D (cA D (es PP)) ∧ cA D (es PP) + cA D (cA D (es PP)) = idem D (.inl (v PP)) :=
    fun PP h => ⟨isSplitIdem_cA (hes PP h).1, by rw [GlobalTheory.DualPairCheck.cA_cA, add_comm, hsum PP h]⟩
  have hcross := GlobalTheory.PlaceDatum.cross_eq_zero (R := AE D) GlobalTheory.PlaceDatum.isUnit_natCast (cA D) es _
    (fun i hi => (hes i hi).1.1) hc
  have hinj : Set.InjOn v (Pg ∪ Q : Finset _) := fun i hi j hj hij => by
    have hi' := Finset.mem_coe.1 hi
    have hj' := Finset.mem_coe.1 hj
    have : es i = es j := GlobalTheory.PlaceDatum.idempotent_eq_of_orthogonal_decomp (hes i hi').1.1 (hes i hi').1.2.1 (hes j hj').1.1 (hes j hj').1.2.1
      (by rw [hsum i hi', hsum j hj', hij]) (hcross i hi' j hj') (hcross j hj' i hi')
    exact GlobalTheory.PlaceVec.isIdemAt_inj (hes i hi') (this ▸ hes j hj')
  have hSB : ∀ PP ∈ Pg ∪ Q, IsSBHalf (cA D (es PP)) (latO S T ΛS ΛT fun _ => True)
      (redFun S T βS βT (cA D (es PP)) PP (ω PP)) := fun PP h =>
    isSBHalf_redFun S T βS βT hS hT (GlobalTheory.SplitScalar.infPart_splitIdem (ha PP h).1) PP _
  refine ⟨?_, fun x hx => ?_⟩
  · choose g hg using fun PP : ↥(Pg ∪ Q) => GlobalTheory.PlaceVec.exists_isThetaAt (base_std hB) hS hT (ha PP.1 PP.2).1.1
      (GlobalTheory.SplitScalar.infPart_splitIdem (ha PP.1 PP.2).1)
      (GlobalTheory.T.split_idempotent_base_function_identity D ψ θ S T sS sT ΛS ΛT f₀ hB _ _ (ha PP.1 PP.2).1 (ha PP.1 PP.2).2).1 (hSB PP.1 PP.2)
    have hi : Function.Injective fun PP : ↥(Pg ∪ Q) => (Sum.inl (v PP.1) : Place D) := fun i j h =>
      Subtype.ext (hinj (Finset.mem_coe.2 i.2) (Finset.mem_coe.2 j.2) (Sum.inl_injective h))
    have key : ∀ (w : FinPl D) (φ : SplitProj D w) (e : AE D), IsIdemOf φ e → ∀ PP ∈ Pg ∪ Q, IsProjAt φ PP →
        IsThetaAt ψ (symplO S T) (heisO ψ S T) (cA D e) (latO S T ΛS ΛT fun _ => True) 1 f₀
          (redFun S T βS βT (cA D e) PP (ω PP))
          (Function.extend (fun PP : ↥(Pg ∪ Q) => (Sum.inl (v PP.1) : Place D)) g (fun _ => f₀) (.inl w)) := by
      intro w φ e he PP h hP
      obtain rfl := ((d2 _ _ _ hP).2.2 e he).2.1 _ (hes PP h)
      obtain rfl := hvφ hP
      rw [hi.extend_apply g _ ⟨PP, h⟩]
      exact hg ⟨PP, h⟩
    refine ⟨Function.extend (fun PP : ↥(Pg ∪ Q) => (Sum.inl (v PP.1) : Place D)) g fun _ => f₀,
      ⟨fun τ => Function.extend_apply' _ _ _ (by rintro ⟨_, ⟨⟩⟩), fun w hw => Function.extend_apply' _ _ _ ?_⟩,
      fun w φ e he mu => ⟨fun PP h hP hmu => ?_, fun PP h hP hmu => ?_⟩⟩
    · rintro ⟨PP, h⟩
      obtain rfl := Sum.inl_injective h
      exact hw PP.1 PP.2 rfl
    · rw [onHalfAdj_princ S T βS βT he hP ht mu hmu, ← ω1 PP h]
      exact key w φ e he PP (Finset.mem_union_left _ h) hP
    · rw [onHalfAdj_top S T βS βT he hP ht mu _ hmu, ← ω2 PP h]
      exact key w φ e he PP (Finset.mem_union_right _ h) hP
  · obtain ⟨⟨b1, b2⟩, hx⟩ := hx
    have hcs : cA D (∑ PP ∈ Pg ∪ Q, es PP) = ∑ PP ∈ Pg ∪ Q, cA D (es PP) := map_sum _ _ _
    refine GlobalTheory.T.thetaFunction_splitProductDatum_isPureTensor D ψ θ S T sS sT ΛS ΛT f₀ μ 𝓕 hB hμ _ (Pg ∪ Q) v (fun PP => cA D (es PP)) ha hinj _ hSB x f _
      (fun PP h => ?_) (fun p hp => ?_) (fun y hy => ?_) (fun y hy => ?_) (hcs ▸ hf)
    · obtain ⟨φ, h1, h2⟩ := hφ PP h
      rcases Finset.mem_union.1 h with h | h
      · rw [ω1 PP h, ← onHalfAdj_princ S T βS βT h1 h2 ht 1 fun _ _ => rfl]
        exact (hx _ φ _ h1 1).1 PP h h2 fun _ _ => rfl
      · obtain ⟨mu, hmu⟩ := (GlobalTheory.PlaceRed.red_dict D _ φ PP h2).2 (ξ PP)
        rw [ω2 PP h, ← onHalfAdj_top S T βS βT h1 h2 ht mu _ hmu]
        exact (hx _ φ _ h1 mu).2 PP h h2 hmu
    · rcases p with w | τ
      · exact b2 w fun PP h h' => hp PP h (congrArg Sum.inl (HeightOneSpectrum.ext h'.symm))
      · exact b1 τ
    · rw [prod_redFun S T βS βT _ es hes ω y (hcs ▸ hy)]
      by_cases hi : IsIntM (frMapAdj S T βS βT y)
      · rw [if_pos ⟨hy, hi⟩, if_pos hi, omegaK_eq, omegaQ_eq, Finset.prod_union hdis]
        congr 1
        · exact Finset.prod_congr rfl fun PP h => by rw [ω1 PP h]
        · exact Finset.prod_congr rfl fun PP h => by rw [ω2 PP h]
      · rw [if_neg fun h => hi h.2, if_neg hi]
    · exact if_neg fun h => hy h.1
end GlobalTheory.AdjVecLocal
