-- Prove2me | solution 1 for UpperTheory.V.ZK.sThetaOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T17:56:48.894068+00:00
-- url     : https://prove2.me/submissions/fdfaa0fa-fd0b-44a6-85da-a6919abb083e

import Definitions.hex_e1.hex_f1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ClassCounting_LemmaKOfSteps
import Definitions.hex_f7.hex_7a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ClassCounting_SThetaOf
import Theorems.hex_29.hex_a8.Thm_Formalism_BasicNotions_HNeZero_ne_one
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_5d.hex_d7.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_card_units
import Theorems.hex_ef.hex_47.Thm_GlobalTheory_CycInertial_coe_gen
import Theorems.hex_30.hex_32.Thm_GlobalTheory_CycInertial_val_eq_one
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.CycInertial.coe_gen
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus


section
noncomputable section
namespace UpperTheory.V.ZK
private theorem gl_hom_transvection_eq_one_of_ne_zero_of_ne_one {k M : Type} [Field k] [CommGroup M] {n : ℕ} (a : k) (ha0 : a ≠ 0) (ha1 : a ≠ 1)
    (Φ : GL (Fin n) k →* M) (t : Matrix.TransvectionStruct (Fin n) k) (u : GL (Fin n) k)
    (hu : (u : Matrix (Fin n) (Fin n) k) = t.toMatrix) : Φ u = 1 := by
  obtain ⟨i, j, hij, c⟩ := t
  change (u : Matrix (Fin n) (Fin n) k) = Matrix.transvection i j c at hu
  have hD : IsUnit (Matrix.diagonal (Function.update (fun _ => (1 : k)) i a)).det := by
    rw [Matrix.det_diagonal, isUnit_iff_ne_zero, Finset.prod_ne_zero_iff]
    intro l _
    rw [Function.update_apply]
    split_ifs
    · exact ha0
    · exact one_ne_zero
  have hT : ∀ x : k, IsUnit (Matrix.transvection i j x).det := by
    intro x
    rw [Matrix.det_transvection_of_ne i j hij]
    exact isUnit_one
  have hcomm : ∀ x : k, Matrix.diagonal (Function.update (fun _ => (1 : k)) i a) * Matrix.transvection i j x =
      Matrix.transvection i j (a * x) * Matrix.diagonal (Function.update (fun _ => (1 : k)) i a) := by
    intro x
    ext r s
    simp only [Matrix.transvection, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.add_apply, Matrix.one_apply,
      Matrix.single_apply, Function.update_apply]
    rcases eq_or_ne r i with rfl | hr <;> rcases eq_or_ne s j with rfl | hs
    · simp [hij, Ne.symm hij]
    · by_cases hrs : r = s
      · subst hrs
        simp [Ne.symm hs]
      · simp [hs, Ne.symm hs, hrs]
    · by_cases hrs : r = s
      · subst hrs
        simp [hr, Ne.symm hr]
      · simp [hr, Ne.symm hr, hrs]
    · by_cases hrs : r = s
      · subst hrs
        simp [hr, Ne.symm hr]
      · simp [hr, Ne.symm hr, hrs]
  let dU := Matrix.nonsingInvUnit _ hD
  let T : k → GL (Fin n) k := fun x => Matrix.nonsingInvUnit _ (hT x)
  have e1 : ∀ x, dU * T x = T (a * x) * dU := fun x => Units.ext (hcomm x)
  have e2 : ∀ x y, T x * T y = T (x + y) := fun x y =>
    Units.ext (Matrix.transvection_mul_transvection_same i j hij x y)
  have hu' : u = T c := Units.ext hu
  have ha : a - 1 ≠ 0 := sub_ne_zero.mpr ha1
  have hx : a * (c / (a - 1)) = c / (a - 1) + c := by
    field_simp
    ring
  have h3 := congrArg Φ (e1 (c / (a - 1)))
  rw [map_mul, map_mul, mul_comm (Φ dU), mul_left_inj, hx, ← e2, map_mul] at h3
  rw [hu']
  exact (mul_eq_left.mp h3.symm)
open Matrix in
private lemma gl_det {k M : Type} [Field k] [CommGroup M] {n : ℕ} (a : k) (ha0 : a ≠ 0) (ha1 : a ≠ 1)
    (Φ : GL (Fin n) k →* M) (w : kˣ →* M)
    (hd : ∀ (g : GL (Fin n) k) (d : Fin n → kˣ), (g : Matrix (Fin n) (Fin n) k) = diagonal (fun i => (d i : k)) →
      Φ g = ∏ i, w (d i)) (g : GL (Fin n) k) : Φ g = w (GeneralLinearGroup.det g) := by
  have key : ∀ A : Matrix (Fin n) (Fin n) k, A.det ≠ 0 →
      ∀ u : GL (Fin n) k, (u : Matrix (Fin n) (Fin n) k) = A → Φ u = w (GeneralLinearGroup.det u) := by
    intro A hA
    refine Matrix.diagonal_transvection_induction_of_det_ne_zero
      (fun A => ∀ u : GL (Fin n) k, (u : Matrix (Fin n) (Fin n) k) = A → Φ u = w (GeneralLinearGroup.det u))
      A hA ?_ ?_ ?_
    · intro D hD u hu
      rw [Matrix.det_diagonal] at hD
      have hD' : ∀ l, D l ≠ 0 := fun l => Finset.prod_ne_zero_iff.mp hD l (Finset.mem_univ l)
      have hdet : GeneralLinearGroup.det u = ∏ l, Units.mk0 (D l) (hD' l) := by
        ext
        rw [GeneralLinearGroup.val_det_apply, hu, Matrix.det_diagonal, Units.coe_prod]
        rfl
      rw [hd u (fun l => Units.mk0 (D l) (hD' l)) hu, hdet, map_prod]
    · intro t u hu
      rw [gl_hom_transvection_eq_one_of_ne_zero_of_ne_one a ha0 ha1 Φ t u hu]
      have h1 : GeneralLinearGroup.det u = 1 := by
        ext
        rw [GeneralLinearGroup.val_det_apply, hu, Matrix.TransvectionStruct.det]
        rfl
      rw [h1, map_one]
    · intro A B hA hB hPA hPB u hu
      have e : u = Matrix.nonsingInvUnit A (isUnit_iff_ne_zero.mpr hA) *
          Matrix.nonsingInvUnit B (isUnit_iff_ne_zero.mpr hB) := Units.ext hu
      rw [e, map_mul, map_mul, hPA _ rfl, hPB _ rfl, map_mul]
  refine key _ ?_ g rfl
  intro h
  have := (GeneralLinearGroup.det g).ne_zero
  rw [GeneralLinearGroup.val_det_apply] at this
  exact this h
private lemma fam_det {k M : Type} [Field k] [Finite k] [CommGroup M] (a : k) (ha0 : a ≠ 0) (ha1 : a ≠ 1)
    (F : ∀ (V : Type) [AddCommGroup V] [Module k V] [Finite V], (V ≃ₗ[k] V) →* M) (w : kˣ →* M)
    (hiso : ∀ (V W : Type) [AddCommGroup V] [Module k V] [Finite V] [AddCommGroup W] [Module k W] [Finite W]
      (φ : V ≃ₗ[k] W) (g : V ≃ₗ[k] V), F W (cj φ g) = F V g)
    (hadd : ∀ (V W : Type) [AddCommGroup V] [Module k V] [Finite V] [AddCommGroup W] [Module k W] [Finite W]
      (g : V ≃ₗ[k] V) (h : W ≃ₗ[k] W), F (V × W) (g.prodCongr h) = F V g * F W h)
    (hone : ∀ u : kˣ, F k (scal k u) = w u)
    (V : Type) [AddCommGroup V] [Module k V] [Finite V] (g : V ≃ₗ[k] V) : F V g = w (LinearEquiv.det g) := by
  classical
  have hdiag : ∀ (n : ℕ) (d : Fin n → kˣ),
      F (Fin n → k) (LinearEquiv.piCongrRight (fun i => scal k (d i))) = ∏ i, w (d i) := by
    intro n
    induction n with
    | zero =>
      intro d
      have h1 : (LinearEquiv.piCongrRight (fun i => scal k (d i)) : (Fin 0 → k) ≃ₗ[k] (Fin 0 → k)) = 1 := by
        ext x i
        exact i.elim0
      rw [h1, map_one, Fin.prod_univ_zero]
    | succ n ih =>
      intro d
      have hc := hiso (k × (Fin n → k)) (Fin (n + 1) → k) (Fin.consLinearEquiv k (fun _ : Fin (n + 1) => k))
        ((scal k (d 0)).prodCongr (LinearEquiv.piCongrRight (fun i => scal k (d i.succ))))
      have he : cj (Fin.consLinearEquiv k (fun _ : Fin (n + 1) => k))
          ((scal k (d 0)).prodCongr (LinearEquiv.piCongrRight (fun i => scal k (d i.succ)))) =
          LinearEquiv.piCongrRight (fun i => scal k (d i)) := by
        ext x i
        refine Fin.cases ?_ ?_ i
        · simp [cj, scal]
        · intro j
          simp [cj, scal]
          rfl
      rw [he, hadd, hone, ih] at hc
      rw [Fin.prod_univ_succ]
      exact hc
  have hstd : ∀ (n : ℕ) (g₀ : (Fin n → k) ≃ₗ[k] (Fin n → k)), F (Fin n → k) g₀ = w (LinearEquiv.det g₀) := by
    intro n g₀
    let Φ : GL (Fin n) k →* M := (F (Fin n → k)).comp
      ((LinearMap.GeneralLinearGroup.generalLinearEquiv k (Fin n → k)).toMonoidHom.comp
        Matrix.GeneralLinearGroup.toLin.toMonoidHom)
    have hΦ : ∀ G : GL (Fin n) k, Φ G = F (Fin n → k)
        (LinearMap.GeneralLinearGroup.generalLinearEquiv k _ (Matrix.GeneralLinearGroup.toLin G)) :=
      fun G => rfl
    have key := gl_det a ha0 ha1 Φ w (by
      intro G d hG
      rw [hΦ, ← hdiag n d]
      congr 1
      ext x i
      simp [LinearMap.GeneralLinearGroup.coeFn_generalLinearEquiv, hG, Matrix.mulVec_diagonal, scal,
        Units.smul_def])
      (Matrix.GeneralLinearGroup.toLin.symm ((LinearMap.GeneralLinearGroup.generalLinearEquiv k _).symm g₀))
    rw [hΦ] at key
    simp only [MulEquiv.apply_symm_apply] at key
    rw [key]
    congr 1
    ext
    set G := Matrix.GeneralLinearGroup.toLin.symm
      ((LinearMap.GeneralLinearGroup.generalLinearEquiv k (Fin n → k)).symm g₀) with hGdef
    have hG : LinearMap.GeneralLinearGroup.generalLinearEquiv k _ (Matrix.GeneralLinearGroup.toLin G) = g₀ := by
      simp [hGdef]
    rw [← hG, LinearEquiv.coe_det, LinearMap.GeneralLinearGroup.generalLinearEquiv_to_linearMap,
      Matrix.GeneralLinearGroup.coe_toLin, Matrix.GeneralLinearGroup.val_det_apply]
    exact (LinearMap.det_toLin' _).symm
  haveI : Module.Finite k V := Module.Finite.of_finite
  have hc := hiso V _ (Module.finBasis k V).equivFun g
  rw [← hc, hstd]
  congr 1
  exact LinearEquiv.det_conj g (Module.finBasis k V).equivFun
private lemma conj_fix (h1 : SChain) {A : Type} [CommRing A] {C G : Type} [Group C] [Group G] (f : C →* G) (g : G)
    (hg : ∀ c, f c * g = g * f c) (m : ℕ) (z : Ch A C m) :
    cm A (MulAut.conj g⁻¹).toMonoidHom m (cm A f m z) = cm A f m z := by
  have h := (h1 A).2.2.1 C G G f (MulAut.conj g⁻¹).toMonoidHom m z
  rw [← h]
  congr 2
  ext c
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv]
  rw [mul_assoc, hg c, inv_mul_cancel_left]
private lemma cyc_cm (h1 : SChain) {A : Type} [CommRing A] {C G : Type} [Group C] [Group G] (f : C →* G)
    {m : ℕ} {z : Ch A C (m + 1)} (hz : Cyc z) : Cyc (cm A f (m + 1) z) := by
  unfold Cyc at *
  rw [(h1 A).2.1, hz, map_zero]
private lemma cyc_prism (h1 : SChain) (h2 : SPrism) {A : Type} [CommRing A] {C G : Type} [Group C] [Group G]
    (f : C →* G) (g : G) (hg : ∀ c, f c * g = g * f c) {m : ℕ} {z : Ch A C (m + 1)} (hz : Cyc z) :
    Cyc (prism A g (m + 1) (cm A f (m + 1) z)) := by
  have hw : Cyc (cm A f (m + 1) z) := cyc_cm h1 f hz
  have hp := h2 A G g m (cm A f (m + 1) z)
  unfold Cyc at hw ⊢
  rw [hw, map_zero, add_zero, conj_fix h1 f g hg (m + 1) z, sub_self] at hp
  exact hp
private lemma scal_comm {k V : Type} [Field k] [AddCommGroup V] [Module k V] (u : kˣ) (g : V ≃ₗ[k] V) :
    scal V u * g = g * scal V u := by
  ext x
  simp [scal, Units.smul_def]
end UpperTheory.V.ZK
end
end

set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.V UpperTheory.V.ZK
namespace UpperTheory.V.ZK
theorem _root_.solution : SThetaOf := by
  intro h1 h2 h3 h4 h5 h6 k _ _ q _ e ζ hζ v
  obtain ⟨t, ht0, htv⟩ := h6 k q e ζ hζ v
  have hcard : ((Nat.card k : ℕ) : ZMod q) = 1 := by
    have hd : q ∣ Nat.card kˣ := by
      rw [hζ.eq_orderOf]
      exact orderOf_dvd_natCard ζ
    rw [Nat.card_units] at hd
    have hpos : 0 < Nat.card k := Nat.card_pos
    rw [← Nat.sub_add_cancel hpos, Nat.cast_add, (ZMod.natCast_eq_zero_iff _ _).2 hd,
      Nat.cast_one, zero_add]
  obtain ⟨θ, hθ, hθk⟩ := h5 k (ZMod q) hcard (2 * e + 1 + 1) t ht0
  refine ⟨θ, hθ, ?_⟩
  unfold HasVal
  intro V _ _ _ x g
  by_cases hq : q = 1
  · subst hq
    exact Subsingleton.elim _ _
  have hq1 : 1 < q := by
    have := NeZero.ne q
    omega
  have ha0 : (ζ : k) ≠ 0 := ζ.ne_zero
  have ha1 : (ζ : k) ≠ 1 := by
    intro h
    exact hζ.ne_one hq1 (Units.val_eq_one.mp h)
  let w : kˣ →* Multiplicative (ZMod q) := MonoidHom.mk'
    (fun u => Multiplicative.ofAdd ((x : ZMod q) ^ (e + 1) * Multiplicative.toAdd (v u)))
    (by
      intro a b
      simp only [map_mul, toAdd_mul, mul_add, ofAdd_add])
  have hP : ∀ (W : Type) [AddCommGroup W] [Module k W] (g' : W ≃ₗ[k] W),
      Cyc (prism (ZMod q) g' (2 * e + 1 + 1)
        (cm (ZMod q) ((scal W).comp (chi q ζ hζ.pow_eq_one x)) (2 * e + 1 + 1) (zc q e))) := by
    intro W _ _ g'
    exact cyc_prism (A := ZMod q) (m := 2 * e + 1) (z := zc q e) h1 h2
      ((scal W).comp (chi q ζ hζ.pow_eq_one x)) g' (fun c => scal_comm (chi q ζ hζ.pow_eq_one x c) g') (h4 q e)
  have hmul : ∀ (W : Type) [AddCommGroup W] [Module k W] [Finite W] (g₁ g₂ : W ≃ₗ[k] W),
      θ W (prism (ZMod q) (g₁ * g₂) (2 * e + 1 + 1)
        (cm (ZMod q) ((scal W).comp (chi q ζ hζ.pow_eq_one x)) (2 * e + 1 + 1) (zc q e))) =
      θ W (prism (ZMod q) g₁ (2 * e + 1 + 1)
        (cm (ZMod q) ((scal W).comp (chi q ζ hζ.pow_eq_one x)) (2 * e + 1 + 1) (zc q e))) +
      θ W (prism (ZMod q) g₂ (2 * e + 1 + 1)
        (cm (ZMod q) ((scal W).comp (chi q ζ hζ.pow_eq_one x)) (2 * e + 1 + 1) (zc q e))) := by
    intro W _ _ _ g₁ g₂
    have hz : Cyc (cm (ZMod q) ((scal W).comp (chi q ζ hζ.pow_eq_one x)) (2 * e + 1 + 1) (zc q e)) :=
      cyc_cm h1 _ (h4 q e)
    have hb := hθ.bdry W _ (h3 (ZMod q) (W ≃ₗ[k] W) g₁ g₂ (2 * e + 1) _ hz)
    rw [conj_fix h1 ((scal W).comp (chi q ζ hζ.pow_eq_one x)) g₁
      (fun c => scal_comm (chi q ζ hζ.pow_eq_one x c) g₁) (2 * e + 1 + 1) (zc q e), map_sub, map_sub,
      sub_eq_zero, sub_eq_iff_eq_add] at hb
    rw [hb, add_comm]
  let F : ∀ (W : Type) [AddCommGroup W] [Module k W] [Finite W], (W ≃ₗ[k] W) →* Multiplicative (ZMod q) :=
    fun W _ _ _ => MonoidHom.mk'
      (fun g₁ => Multiplicative.ofAdd (θ W (prism (ZMod q) g₁ (2 * e + 1 + 1)
        (cm (ZMod q) ((scal W).comp (chi q ζ hζ.pow_eq_one x)) (2 * e + 1 + 1) (zc q e)))))
      (fun g₁ g₂ => by simp only [hmul W g₁ g₂, ofAdd_add])
  have key := fam_det (ζ : k) ha0 ha1 F w ?_ ?_ ?_ V g
  · exact Multiplicative.ofAdd.injective key
  · intro V' W' _ _ _ _ _ _ φ g'
    show Multiplicative.ofAdd _ = Multiplicative.ofAdd _
    congr 1
    have hc : (cj φ).comp ((scal V').comp (chi q ζ hζ.pow_eq_one x)) =
        (scal W').comp (chi q ζ hζ.pow_eq_one x) := by
      ext u y
      simp [cj, scal, Units.smul_def]
    rw [← hθ.iso V' W' φ _ (hP V' g'), (h1 _).2.2.2.1, ← (h1 _).2.2.1, hc]
  · intro V' W' _ _ _ _ _ _ g₁ g₂
    let f : Cq q →* (V' ≃ₗ[k] V') × (W' ≃ₗ[k] W') :=
      MonoidHom.prod ((scal V').comp (chi q ζ hζ.pow_eq_one x)) ((scal W').comp (chi q ζ hζ.pow_eq_one x))
    have hy := cyc_prism h1 h2 f (g₁, g₂) (fun c => Prod.ext (scal_comm _ g₁) (scal_comm _ g₂)) (h4 q e)
    have ha := hθ.add _ V' W' (MonoidHom.fst _ _) (MonoidHom.snd _ _) _ hy
    rw [(h1 _).2.2.2.1, (h1 _).2.2.2.1, (h1 _).2.2.2.1, ← (h1 _).2.2.1, ← (h1 _).2.2.1,
      ← (h1 _).2.2.1] at ha
    show Multiplicative.ofAdd _ = Multiplicative.ofAdd _ * Multiplicative.ofAdd _
    rw [← ofAdd_add]
    congr 1
  · intro u
    have hy := cyc_prism h1 h2 (chi q ζ hζ.pow_eq_one x) u (fun c => mul_comm _ _) (h4 q e)
    have hu := hθk _ hy
    rw [htv x u, (h1 _).2.2.2.1, ← (h1 _).2.2.1] at hu
    show Multiplicative.ofAdd _ = Multiplicative.ofAdd _
    rw [hu]
end UpperTheory.V.ZK
