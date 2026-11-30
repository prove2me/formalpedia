-- Prove2me | solution 1 for GlobalTheory.Published.GreenModel.green_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T03:57:30.850511+00:00
-- url     : https://prove2.me/submissions/d69aa66d-f6ca-4e17-af23-ccd83693ed2a

import Mathlib
import Definitions.hex_e6.hex_a0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CharacterIdempotents_Scalar
import Definitions.hex_a4.hex_47.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_MemRootsBarXSubC
import Definitions.hex_da.hex_d8.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__GreenCuspidalIff_7e75138a724f7143
import Definitions.hex_11.hex_fd.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ExistsEigenvalueGLOneEqCuspidalLabelGen_dec3bbb779c6c330
import Theorems.hex_50.hex_0c.Thm_GlobalTheory_Published_GreenModel_isIrr_hom
import Theorems.hex_c3.hex_94.Thm_GlobalTheory_Published_GreenModel_ev_inj
import Theorems.hex_5f.hex_bf.Thm_GlobalTheory_Published_GreenModel_lab_eq
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_5d.hex_d7.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_card_units
import Theorems.hex_e8.hex_6a.Thm_GlobalTheory_GLq_Model_thetaOf_gen_pow
import Theorems.hex_5a.hex_38.Thm_PI_CharIdemW_end_one_ne_zero
import Theorems.hex_1c.hex_80.Thm_PI_CharIdemW_scalar
import Theorems.hex_8a.hex_8f.Thm_PI_CharIdemW_schur_scalar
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
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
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
namespace GlobalTheory.Published.GreenModel
open Polynomial Formalism.CyclotomicNorms GlobalTheory.GLq GlobalTheory.GLq.Model CategoryTheory
variable {g : ℕ} [hg : Fact g.Prime]
open Polynomial CategoryTheory in
variable {g : ℕ} [hg : Fact g.Prime] in
private theorem exists_ne_zero_gn_one_ev_eq_gen_one (L : _root_.GlobalTheory.GLq.LabelDatum g) :
    ∃ c : ZMod g, c ≠ 0 ∧ ∃ y : _root_.GlobalTheory.GLq.Gn g 1,
      (y : _root_.GlobalTheory.GLq.Mt g 1) 0 0 = c ∧ _root_.GlobalTheory.Published.GreenModel.ev y = L.gen 1 := by
  haveI : NeZero (g ^ 1 - 1) := ⟨pow_one_sub_one_pos.ne'⟩
  obtain ⟨u, hu⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod g)ˣ)
  have hu' : IsPrimitiveRoot (u : ZMod g) (g ^ 1 - 1) := by
    rw [IsPrimitiveRoot.coe_units_iff, pow_one, ← ZMod.card_units g, ← Nat.card_eq_fintype_card,
      ← hu]
    exact IsPrimitiveRoot.orderOf u
  obtain ⟨i, -, hi⟩ := (hu'.map_of_injective (algebraMap (ZMod g) (_root_.Formalism.CyclotomicNorms.Fbar g)).injective).eq_pow_of_pow_eq_one
    (isPrimitiveRoot_gen_one L).pow_eq_one
  have hc : (u : ZMod g) ^ i ≠ 0 := pow_ne_zero _ u.ne_zero
  let y : GL (Fin 1) (ZMod g) :=
    Units.map (Matrix.scalar (Fin 1) : ZMod g →+* Matrix (Fin 1) (Fin 1) (ZMod g)).toMonoidHom
      (Units.mk0 _ hc)
  have hy : (y : _root_.GlobalTheory.GLq.Mt g 1) 0 0 = (u : ZMod g) ^ i := by
    simp [y, Matrix.scalar_apply]
  refine ⟨_, hc, y, hy, ?_⟩
  change algebraMap (ZMod g) (_root_.Formalism.CyclotomicNorms.Fbar g) ((y : _root_.GlobalTheory.GLq.Mt g 1) 0 0) = _
  rw [hy, map_pow, hi]
open Polynomial CategoryTheory in
private theorem character_one_and_mul_of_simple_of_comm {G : Type} [Group G] [Fintype G]
    (hcomm : ∀ a b : G, a * b = b * a) (V : FDRep ℂ G) [Simple V] :
    V.character 1 = 1 ∧ ∀ a b, V.character (a * b) = V.character a * V.character b := by
  have hscalar : ∀ h : G, ∃ c : ℂ, V.ρ h = c • 1 := fun h =>
    _root_.PI.CharIdemW.schur_scalar V (V.ρ h) fun k => by rw [← map_mul, ← map_mul, hcomm]
  choose c hc using hscalar
  have hne : (1 : Module.End ℂ V.V) ≠ 0 := _root_.PI.CharIdemW.end_one_ne_zero V
  have hinj : Function.Injective fun t : ℂ => t • (1 : Module.End ℂ V.V) :=
    smul_left_injective ℂ hne
  have hmul : ∀ a b, c (a * b) = c a * c b := by
    intro a b
    apply hinj
    simp only
    rw [← hc, map_mul, hc, hc, smul_mul_smul_comm, one_mul]
  have hone : c 1 = 1 := by
    apply hinj
    simp only
    rw [← hc, map_one, one_smul]
  have hchar : ∀ h, V.character h = c h * (Module.finrank ℂ V.V : ℂ) := by
    intro h
    rw [FDRep.character, hc, map_smul, LinearMap.trace_one, smul_eq_mul]
  have hnorm := (FDRep.simple_iff_char_is_norm_one V).1 inferInstance
  have hsum : ∀ h : G, V.character h * V.character h⁻¹ = (Module.finrank ℂ V.V : ℂ) ^ 2 := by
    intro h
    rw [hchar, hchar]
    have : c h * c h⁻¹ = 1 := by rw [← hmul, mul_inv_cancel, hone]
    linear_combination (Module.finrank ℂ V.V : ℂ) ^ 2 * this
  simp only [hsum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Nat.card_eq_fintype_card] at hnorm
  have hcard : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hsq : ((Module.finrank ℂ V.V ^ 2 : ℕ) : ℂ) = ((1 : ℕ) : ℂ) := by
    push_cast
    exact (mul_eq_left₀ hcard).1 hnorm
  have hn : Module.finrank ℂ V.V = 1 := by
    have := Nat.cast_injective hsq
    simpa using this
  refine ⟨by rw [hchar, hone, hn]; simp, fun a b => ?_⟩
  rw [hchar, hchar, hchar, hmul, hn]
  simp
open Polynomial CategoryTheory in
variable {g : ℕ} [hg : Fact g.Prime] in
private theorem gn_one_mul_comm (x y : _root_.GlobalTheory.GLq.Gn g 1) : x * y = y * x :=
  _root_.GlobalTheory.Published.GreenModel.ev_inj (by rw [map_mul, map_mul, mul_comm])
end GlobalTheory.Published.GreenModel
end
end

set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Published GlobalTheory.Published.GreenModel
open Polynomial Formalism.CyclotomicNorms GlobalTheory.GLq GlobalTheory.GLq.Model CategoryTheory
variable {g : ℕ} [hg : Fact g.Prime]
open Polynomial CategoryTheory
variable {g : ℕ} [hg : Fact g.Prime]
namespace GlobalTheory.Published.GreenModel
namespace _root_.GlobalTheory.Published.GreenModel
theorem _root_.solution (L : _root_.GlobalTheory.GLq.LabelDatum g) :
    ∃ τ : (ZMod g)[X] → _root_.GlobalTheory.GLq.Gn g 1 → ℂ,
    (∀ P, _root_.GlobalTheory.GLq.IsPrimeLab 1 P → _root_.GlobalTheory.GLq.IsCuspOf L P (τ P) ∧
      τ P 1 = ∏ i ∈ Finset.Ico 1 1, ((g : ℂ) ^ i - 1)) ∧
    (∀ P P', _root_.GlobalTheory.GLq.IsPrimeLab 1 P → _root_.GlobalTheory.GLq.IsPrimeLab 1 P' →
      τ P = τ P' → P = P') ∧
    ∀ χ : _root_.GlobalTheory.GLq.Gn g 1 → ℂ, _root_.GlobalTheory.GLq.IsCusp χ →
      ∃ P, _root_.GlobalTheory.GLq.IsPrimeLab 1 P ∧ χ = τ P := by
  classical
  have hlab : ∀ {P : (ZMod g)[X]}, _root_.GlobalTheory.GLq.IsPrimeLab 1 P → -P.coeff 0 ≠ 0 :=
    fun h => neg_ne_zero.mpr h.2.2.1
  refine ⟨fun P => if h : _root_.GlobalTheory.GLq.IsPrimeLab 1 P then
      ⇑(_root_.GlobalTheory.Published.GreenModel.th L (hlab h)) else fun _ => 0, ?_, ?_, ?_⟩
  · intro P hP
    simp only [dif_pos hP]
    refine ⟨⟨hP, ⟨one_pos, _root_.GlobalTheory.Published.GreenModel.isIrr_hom _,
      fun a ha ha' => absurd ha' (by omega)⟩, ?_⟩, by simp⟩
    intro x hx y _ z hz
    have hPe := _root_.GlobalTheory.Published.GreenModel.lab_eq hP
    have hx' : x = algebraMap (ZMod g) (_root_.Formalism.CyclotomicNorms.Fbar g) (-P.coeff 0) := by
      unfold _root_.Formalism.CyclotomicNorms.rootsBar at hx
      rw [hPe, Polynomial.map_sub, map_X, map_C, roots_X_sub_C, Multiset.mem_singleton] at hx
      exact hx
    have hcp : (y : Matrix (Fin 1) (Fin 1) (ZMod g)).charpoly =
        X - C ((y : Matrix (Fin 1) (Fin 1) (ZMod g)) 0 0) := by
      rw [Matrix.charpoly, Matrix.det_fin_one, Matrix.charmatrix_apply_eq]
    have hz' : z = _root_.GlobalTheory.Published.GreenModel.ev y := by
      unfold _root_.Formalism.CyclotomicNorms.rootsBar at hz
      rw [hcp, Polynomial.map_sub, map_X, map_C, roots_X_sub_C, Multiset.mem_singleton] at hz
      exact hz
    subst hx' hz'
    simp only [Nat.sub_self, pow_zero, one_mul, Finset.sum_range_one, pow_one]
    rfl
  · intro P P' hP hP' he
    obtain ⟨c, hc, y0, -, hy0⟩ := exists_ne_zero_gn_one_ev_eq_gen_one L
    have h1 := congrFun he y0
    simp only [dif_pos hP, dif_pos hP'] at h1
    have key : ∀ {b : ZMod g} (hb : b ≠ 0), _root_.GlobalTheory.Published.GreenModel.th L hb y0 =
        L.teich (algebraMap (ZMod g) (_root_.Formalism.CyclotomicNorms.Fbar g) b) := by
      intro b hb
      change _root_.GlobalTheory.GLq.thetaOf L 1 _ (_root_.GlobalTheory.Published.GreenModel.ev y0) = _
      rw [hy0, ← pow_one (L.gen 1),
        _root_.GlobalTheory.GLq.Model.thetaOf_gen_pow L one_pos (_root_.GlobalTheory.Published.GreenModel.alg_pow hb), pow_one]
    rw [key, key] at h1
    have h2 := L.teich_inj _ _ ((_root_.map_ne_zero _).2 (hlab hP))
      ((_root_.map_ne_zero _).2 (hlab hP')) h1
    have hb := (algebraMap (ZMod g) (_root_.Formalism.CyclotomicNorms.Fbar g)).injective h2
    rw [_root_.GlobalTheory.Published.GreenModel.lab_eq hP,
      _root_.GlobalTheory.Published.GreenModel.lab_eq hP', hb]
  · intro χ hχ
    obtain ⟨-, ⟨V, hVs, hV⟩, -⟩ := hχ
    haveI := hVs
    have hm := character_one_and_mul_of_simple_of_comm gn_one_mul_comm V
    let ψ : _root_.GlobalTheory.GLq.Gn g 1 →* ℂ :=
      { toFun := χ
        map_one' := by rw [← hV]; exact hm.1
        map_mul' := fun a b => by simp only [← hV]; exact hm.2 a b }
    obtain ⟨c, hc, y0, hyc, hy0⟩ := exists_ne_zero_gn_one_ev_eq_gen_one L
    have hcg : algebraMap (ZMod g) (_root_.Formalism.CyclotomicNorms.Fbar g) c = L.gen 1 := by
      rw [← hyc]; exact hy0
    have hgen0 : L.gen 1 ≠ 0 := by
      rw [← hcg]; exact (_root_.map_ne_zero _).2 hc
    have hζ : IsPrimitiveRoot (L.teich (L.gen 1))
        (g ^ 1 - 1) := by
      refine IsPrimitiveRoot.mk_of_lt _ pow_one_sub_one_pos ?_ ?_
      · rw [← map_pow, (isPrimitiveRoot_gen_one L).pow_eq_one, map_one]
      · intro l hl hl' h
        rw [← map_pow, ← map_one L.teich] at h
        have := L.teich_inj _ _ (pow_ne_zero _ hgen0) one_ne_zero h
        refine pow_ne_one_of_lt_orderOf hl.ne' ?_ this
        rw [L.gen_order 1 one_pos]
        exact hl'
    have hy0pow : y0 ^ (g ^ 1 - 1) = 1 := _root_.GlobalTheory.Published.GreenModel.ev_inj (by
      rw [map_pow, hy0, (isPrimitiveRoot_gen_one L).pow_eq_one, map_one])
    haveI : NeZero (g ^ 1 - 1) := ⟨pow_one_sub_one_pos.ne'⟩
    obtain ⟨k, -, hk⟩ := hζ.eq_pow_of_pow_eq_one
      (show ψ y0 ^ (g ^ 1 - 1) = 1 by rw [← map_pow, hy0pow, map_one])
    have hck : c ^ k ≠ 0 := pow_ne_zero _ hc
    have hP : _root_.GlobalTheory.GLq.IsPrimeLab 1 (X - C (c ^ k)) :=
      ⟨monic_X_sub_C _, irreducible_X_sub_C _, by
        rw [coeff_sub, coeff_X_zero, coeff_C_zero, zero_sub, neg_ne_zero]; exact hck,
      natDegree_X_sub_C _⟩
    refine ⟨X - C (c ^ k), hP, ?_⟩
    funext y
    simp only [dif_pos hP]
    obtain ⟨n, hn⟩ := _root_.GlobalTheory.Published.GreenModel.ev_eq L y
    have hy : y = y0 ^ n := _root_.GlobalTheory.Published.GreenModel.ev_inj (by rw [hn, map_pow, hy0])
    change χ y = _root_.GlobalTheory.GLq.thetaOf L 1
      (algebraMap (ZMod g) (_root_.Formalism.CyclotomicNorms.Fbar g) (-(X - C (c ^ k) : (ZMod g)[X]).coeff 0))
      (_root_.GlobalTheory.Published.GreenModel.ev y)
    rw [hn, _root_.GlobalTheory.GLq.Model.thetaOf_gen_pow L one_pos (_root_.GlobalTheory.Published.GreenModel.alg_pow (hlab hP))]
    have hcoef : -(X - C (c ^ k) : (ZMod g)[X]).coeff 0 = c ^ k := by
      rw [coeff_sub, coeff_X_zero, coeff_C_zero, zero_sub, neg_neg]
    rw [hcoef, map_pow, hcg, map_pow, hk, hy]
    exact map_pow ψ y0 n
end _root_.GlobalTheory.Published.GreenModel
end GlobalTheory.Published.GreenModel
