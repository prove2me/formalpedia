-- Prove2me | solution 1 for UpperTheory.V.Pr.goodPtOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:55:49.415989+00:00
-- url     : https://prove2.me/submissions/dd1c42fe-5a03-45fd-b109-2c04ec7d16ea

import Definitions.hex_8c.hex_bf.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_SecondThirdPrimeConditionTransferAlt
import Definitions.hex_f0.hex_a5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_Integral
import Definitions.hex_42.hex_cd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_PointLoc
import Definitions.hex_ae.hex_fe.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_IrrOfConn
import Definitions.hex_21.hex_74.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_CharpolyFlag
import Definitions.hex_c5.hex_3d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_DGmap
import Definitions.hex_58.hex_74.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_DeterminantRepresentations_InjTest
import Definitions.hex_7a.hex_3b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_GoodPtOf
import Theorems.hex_5a.hex_7e.Thm_GlobalTheory_constDerivEval_X
import Theorems.hex_61.hex_96.Thm_GlobalTheory_mvEvalAdic_C
import Theorems.hex_65.hex_84.Thm_GlobalTheory_mvEvalAdic_X
import Theorems.hex_c3.hex_ff.Thm_GlobalTheory_mvEvalAdic_coe
import Theorems.hex_bc.hex_70.Thm_GlobalTheory_pderivEval_X
import Theorems.hex_fe.hex_52.Thm_P2M_UpperTheory_V_abelian__ev_C_7eb6eca78d51
import Theorems.hex_e0.hex_15.Thm_P2M_UpperTheory_V_abelian__ev_X_94e100ce861c
import Theorems.hex_9e.hex_bb.Thm_P2M_UpperTheory_V_abelian__pt_ofPt_5f314b0a873d
import Theorems.hex_24.hex_6c.Thm_UpperTheory_V_Alg_Lift_map_hom
import Theorems.hex_53.hex_8d.Thm_UpperTheory_V_AlgebraTools_Det_injTest
import Theorems.hex_07.hex_72.Thm_UpperTheory_V_CA_d_gmap
import Theorems.hex_30.hex_e8.Thm_UpperTheory_V_Fr_NRep_map_map
import Theorems.hex_a8.hex_55.Thm_UpperTheory_V_Fr_chRep_apply
import Theorems.hex_39.hex_83.Thm_UpperTheory_V_Fr_point_loc
import Theorems.hex_a5.hex_c6.Thm_UpperTheory_V_Fr_types
import Theorems.hex_ba.hex_1d.Thm_UpperTheory_V_U3_unitaryThreeReflection_left
import Theorems.hex_07.hex_5c.Thm_UpperTheory_V_U3_unitaryThreeReflection_right
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.constDerivEval_X
attribute [local simp] GlobalTheory.mvEvalAdic_C
attribute [local simp] GlobalTheory.mvEvalAdic_X
attribute [local simp] GlobalTheory.mvEvalAdic_coe
attribute [local simp] GlobalTheory.pderivEval_X
attribute [local simp] P2M_UpperTheory_V_abelian__ev_C_7eb6eca78d51
attribute [local simp] P2M_UpperTheory_V_abelian__ev_X_94e100ce861c
attribute [local simp] P2M_UpperTheory_V_abelian__pt_ofPt_5f314b0a873d
attribute [local simp] UpperTheory.V.Alg.Lift.map_hom
attribute [local simp] UpperTheory.V.Fr.chRep_apply
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_left
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_right


section
set_option linter.overlappingInstances false
open IsLocalRing Matrix UpperTheory.V UpperTheory.V.Alg UpperTheory.V.U3 UpperTheory.V.Fr UpperTheory.V.Pr
section
variable {l : ℕ} [Fact l.Prime] {O : Type} [CommRing O] [IsLocalRing O] [Algebra ℤ_[l] O]
  {F : Frame l (ResidueField O)} {n : ℕ} {G : W.GFrame l} {r : W.Resid G O n} (K : TwLink F r)
  {A A' : Type} [CommRing A] [Algebra O A] [CommRing A'] [Algebra O A']
private theorem tw_map (f : A →ₐ[O] A') (ρ : NRep F n A) :
    (W.GDet.ofRep (K.tw ρ)).map (f : A →+* A') = W.GDet.ofRep (K.tw (ρ.map (f : A →+* A'))) := by
  rw [(CA.d_gmap (W.GDet.ofRep (K.tw ρ))).2.2.2]
  congr 1
  ext g i j
  simp [TwLink.tw, TwLink.κA]
private theorem twψ_map (f : A →ₐ[O] A') (ρ : NRep F n A) (v : G.Vl) (i : Fin n) :
    W.pushCh (f : A →+* A') (K.twψ ρ v i) = K.twψ (ρ.map (f : A →+* A')) v i := by
  ext g
  simp [TwLink.twψ, TwLink.κA]
private theorem maps_comp (B : W.UniversalOrdinaryDeterminantRing r) (φ : B.B →ₐ[O] A) (f : A →ₐ[O] A') (ρ : NRep F n A)
    (h : B.u.Maps (φ : B.B →+* A) (W.GDet.ofRep (K.tw ρ)) (K.twψ ρ)) :
    B.u.Maps ((f.comp φ : B.B →ₐ[O] A') : B.B →+* A') (W.GDet.ofRep (K.tw (ρ.map (f : A →+* A'))))
      (K.twψ (ρ.map (f : A →+* A'))) := by
  refine ⟨?_, fun v i => ?_⟩
  · rw [← tw_map, ← h.1, (CA.d_gmap B.u.D).2.1]
    rfl
  · rw [← twψ_map, ← h.2]
    rfl
private theorem maps_of_inj (B : W.UniversalOrdinaryDeterminantRing r) (φ : B.B →ₐ[O] A) (f : A →ₐ[O] A') (hf : Function.Injective f)
    (ρ : NRep F n A)
    (h : B.u.Maps ((f.comp φ : B.B →ₐ[O] A') : B.B →+* A') (W.GDet.ofRep (K.tw (ρ.map (f : A →+* A'))))
      (K.twψ (ρ.map (f : A →+* A')))) :
    B.u.Maps (φ : B.B →+* A) (W.GDet.ofRep (K.tw ρ)) (K.twψ ρ) := by
  have hc : ((f.comp φ : B.B →ₐ[O] A') : B.B →+* A') = (f : A →+* A').comp (φ : B.B →+* A) := rfl
  have hinj : Function.Injective (f : A →+* A') := hf
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, fun v i => ?_⟩
  · refine (UpperTheory.V.AlgebraTools.Det.injTest (X := Unit) (fun _ => A') (fun _ => (f : A →+* A'))
      (fun a ha => hinj (by rw [ha (), map_zero]))).1 _ _ (fun _ => ?_)
    rw [(UpperTheory.V.CA.d_gmap B.u.D).2.1, ← hc, h1, tw_map]
  · ext g
    have := congrArg (fun χ => ((χ g : A'ˣ) : A')) (h2 v i)
    simp only [hc, ← twψ_map] at this
    exact hinj this
end
end

set_option autoImplicit false
set_option linter.overlappingInstances false
open IsLocalRing Matrix UpperTheory.V UpperTheory.V.Alg UpperTheory.V.U3 UpperTheory.V.Fr UpperTheory.V.Pr
namespace UpperTheory.V.Pr
theorem _root_.solution :
    ∀ (l : ℕ) [Fact l.Prime] (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [UpperTheory.V.Fr.IsCoef l O] [Algebra ℤ_[l] O] (F : UpperTheory.V.Fr.Frame l (IsLocalRing.ResidueField O)) (n : ℕ) (T : UpperTheory.V.Pr.Setup F n), T.GoodPtOf := by
  intro l _ O _ _ _ _ _ F n T Φ hΦ J hJ A _ _ _ ρ hρ K' _ j hj hirr
  have hcl : CA.IsCL O A :=
    { noeth := PrincipalIdealRing.isNoetherianRing
      complete := inferInstance
      isLocalHom := inferInstance
      res_fin := Module.Finite.of_finite }
  obtain ⟨ξ, hξ, -⟩ := point_loc T.ok T.n23 T.S A hcl (ResidueField.map (algebraMap O A)) (fun _ => rfl) ρ
    hρ.cont hρ.bar
  have hTI : T.S.u.TI (RingHom.ker (j.comp (ξ : T.S.A →+* A))) := by
    refine (types T.ok T.n23 T.S K' (j.comp (ξ : T.S.A →+* A))).1.1 ?_
    rw [← NRep.map_map, hξ]
    exact hirr
  have hle := hJ _ (RingHom.ker_isPrime _) hTI
  refine ⟨ξ.comp (T.S.inc.comp Φ), fun x hx => ?_, ?_⟩
  · have h1 := hle (Ideal.mem_map_of_mem _ hx)
    exact hj (Eq.trans h1 (map_zero j).symm)
  · have hu : T.S.u.map (T.S.A.val : T.S.A →+* T.S.R) = T.S.ρ := by
      refine NRep.ext ?_ ?_
      · ext g i j
        rfl
      · funext v i
        ext g
        rfl
    have hc : T.S.A.val.comp (T.S.inc.comp Φ) = T.S.B.val.comp Φ := AlgHom.ext fun _ => rfl
    have h2 := maps_comp T.K T.B (T.S.inc.comp Φ) ξ T.S.u
      (maps_of_inj T.K T.B (T.S.inc.comp Φ) T.S.A.val Subtype.val_injective T.S.u (by rw [hu, hc]; exact hΦ))
    rwa [hξ] at h2
end UpperTheory.V.Pr
